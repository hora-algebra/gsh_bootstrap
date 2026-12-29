module

public import GSH.Mixed.Patterns
public import GSH.Mixed.Geom.Syntax

@[expose] public section

/-!
The pure part of a frame can have arbitrarily many copies.
All the remaining data have finite domains before the late clock.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D : Type} {d : Nat} {w : Word α} {t : Tape α M D d}

theorem prefix_power (u : Word α) (n : Nat) : power u (n+1)=u++power u n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    change power u (n+1) ++ u = u ++ (power u n ++ u)
    rw [ih,List.append_assoc]

theorem copies (u : Word α) (n : Nat) :
    Pieces (fun x : Tape α M D d => x=Tape.plain u) (Tape.plain (power u n)) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [prefix_power,Tape.plain_append]; exact Pieces.join rfl ih

theorem as_copies (h : Pieces (fun x : Tape α M D d => x=Tape.plain w) t) :
    ∃ n, t=Tape.plain (power w n) := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | cons _ t _ ih =>
    obtain ⟨n,rfl⟩ := ih
    exact ⟨n+1,by rw [t,prefix_power,Tape.plain_append]⟩

theorem repeatable (u : Word α) :
    Observable (fun x : Tape α M D d => ∃ n, x=Tape.plain (power u n)) := by
  apply (Observable.exact_word _).pieces.iff (p:=Pieces (fun x => x=Tape.plain u))
  intro x
  constructor
  · exact as_copies
  · rintro ⟨n,rfl⟩; exact copies _ _

abbrev Basis (α M D : Type) (d : Nat) := {f : Frame α M D d // f.copies=0}

namespace Basis

theorem listed (d : Nat) (ha : Listed α) (hm : Listed M) (hd : Listed D) :
    Listed (Basis α M D d) := by
  let trim := Listed.fin (3*d+1)
  let headers := ((Listed.fin (d+1)).prod ((arrows (Listed.fin d) ha).prod (trim.prod trim)))
  let sides := hm.opt.prod (PacketSpec.bools.prod (hm.opt.prod (Kind.listed.prod hd)))
  apply Stages.listed_inj (headers.prod sides)
    (fun ⟨a,_⟩ => ((a.q,a.phase,a.startTrim,a.endTrim),
      (a.initial,a.extra,a.terminal,a.kind,a.payload)))
  rintro ⟨⟨_,_,_,_,_,_,n,_,_,_⟩,e⟩ ⟨⟨_,_,_,_,_,_,m,_,_,_⟩,f⟩
  change n=0 at e
  change m=0 at f
  subst n m
  simp; intros; simp_all

def erase (f : Frame α M D d) : Basis α M D d := ⟨{ f with copies := 0 },rfl⟩

def actual (b : Basis α M D d) (n : Nat) := { b.val with copies := n }

theorem recover (f : Frame α M D d) : (erase f).actual f.copies=f := rfl

theorem valid (b : Basis α M D d) (L n : Nat) :
    (b.actual n).Admissible L ↔ b.val.Admissible 0 ∧
      (b.val.kind≠.passive → L≤(Tape.plain (M:=M) (D:=D) (d:=d)
        (power b.val.block n)).length) := by
  have e : (Tape.plain (M:=M) (D:=D) (d:=d) (power b.val.block n)).length=n*b.val.q.val := by
    simp [Tape.plain,Frame.power_length]
  rw [e]
  constructor
  · intro h
    exact ⟨⟨h.positive,h.primitive,h.starts,h.ends,h.single,
      fun k => ⟨Nat.zero_le _,(h.active k).2⟩⟩,fun k => (h.active k).1⟩

  · rintro ⟨h,y⟩
    exact ⟨h.positive,h.primitive,h.starts,h.ends,h.single,fun k => ⟨y k,(h.active k).2⟩⟩

end Basis
end
end GSH.Mixed.Cold
