module

public import GSH.Mixed.Around
public import GSH.Mixed.Geom.Slots

@[expose] public section

/-!
The exclusive stop is read at any letter gap, from the last hard
frame or from the end. No tag or external assignment at a
hypothetical cut is consulted.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M D V : Type} {d L : Nat} {s : GSH.Sites.Scale} {g : RawScale}

structure Closes (L : Nat) (t u : Tape α M D d) (f : Frame α M D d) : Prop where
  ending : t=u++f.emit
  valid : f.Admissible L
  hard : f.kind.hard

namespace Closes
variable {t u v : Tape α M D d} {f r : Frame α M D d}

theorem tail (h : Closes L t u f) (k : Closes L t v r)
    (w : Tape α M D d) (e : f.emit=w++r.emit) : w=[] ∧ f.startTrim=r.startTrim := by
  rw [(h.valid.pure (Kind.active h.hard)).2,(k.valid.pure (Kind.active k.hard)).2] at e
  cases w with
  | nil =>
    have a : f.opening=r.opening := (List.cons.inj e).1
    unfold Frame.opening at a
    exact ⟨rfl,(Symbol.input.inj a).2.2⟩
  | cons b w =>
    have a : Tape.plain f.writing ++ [f.closing] =
        w ++ ([r.opening] ++ Tape.plain r.writing ++ [r.closing]) := (List.cons.inj e).2
    have b : r.opening ∈ Tape.plain f.writing ++ [f.closing] := by
      rw [a]
      simp
    simp [Frame.opening,Tape.plain,Frame.closing] at b

theorem fixed (h : Closes L t u f) (k : Closes L t v r) :
    u=v ∧ f.startTrim=r.startTrim := by
  rcases List.append_eq_append_iff.mp (h.ending.symm.trans k.ending) with ⟨w,a,b⟩|⟨w,a,b⟩
  · obtain ⟨rfl,c⟩ := h.tail k w b
    exact ⟨by simpa using a.symm,c⟩
  · obtain ⟨rfl,c⟩ := k.tail h w b
    exact ⟨by simpa using a,c.symm⟩

theorem same (h : Closes L t u f) (k : Closes L t v r) (s : GSH.Sites.Scale) :
    halt s u f=halt s v r := by
  unfold halt
  rw [(h.fixed k).1,(h.fixed k).2]

theorem positive (h : Closes L t u f) : Tape.seals t ≠ 0 := by
  simp [h.ending,h.hard]

theorem within (h : Closes L t u f) (w : Wide s d L) :
    halt s u f≤headAt t := by
  have := (h.valid.pure (Kind.active h.hard)).1
  have := w.long
  rw [h.ending,head_advance]
  simp only [headAt,Frame.letters_emit,halt]
  omega

end Closes

def lastBound (s : GSH.Sites.Scale) (L : Nat) (t : Tape α M D d) :=
  if e : ∃ n, ∃ u f, Closes L t u f ∧ halt s u f=n then e.choose else headAt t+1

namespace lastBound
variable {t u : Tape α M D d} {f : Frame α M D d}

theorem last (h : Closes L t u f) (s : GSH.Sites.Scale) :
    lastBound s L t=halt s u f := by
  unfold lastBound
  split
  · rename_i e
    obtain ⟨v,r,k,b⟩ := e.choose_spec
    exact b.symm.trans (k.same h s)
  · rename_i e
    exact False.elim (e ⟨_,_,_,h,rfl⟩)

theorem whole (t : Tape α M D d) (h : ¬ ∃ u f, Closes L t u f) (s : GSH.Sites.Scale) :
    lastBound s L t=headAt t+1 := by
  unfold lastBound
  split
  · rename_i e;obtain ⟨_,u,f,k,_⟩ := e;exact (h ⟨_,_,k⟩).elim
  · rfl

theorem final (L : Nat) (t : Tape α M D d) (h : Tape.seals t=0) (s : GSH.Sites.Scale) :
    lastBound s L t=headAt t+1 :=
  whole _ (fun ⟨_,_,k⟩ => k.positive h) _

theorem within (t : Tape α M D d) (w : Wide s d L) :
    lastBound s L t≤headAt t+1 := by
  by_cases e : ∃ u f, Closes L t u f
  · obtain ⟨u,f,h⟩ := e
    rw [last h]
    exact Nat.le_succ_of_le (h.within w)
  exact Nat.le_of_eq (whole _ e _)

def ends (s : GSH.Sites.Scale) (L : Nat) (t : Tape α M D d) (n : Nat) :=
  ∃ u f, Closes L t u f ∧ halt s u f≤n

def atCut (s : GSH.Sites.Scale) (L : Nat) (t : Tape α M D d)
    (n : Nat) (b : Basis α M D d) :=
  ∃ u v, t=u++v ∧ slabAt b L v ∧ b.val.kind.hard ∧
    headAt u+100*s.δ-b.val.startTrim.val≤n

theorem at_basis (w : Wide s d L) (b : Basis α M D d) :
    Marked (fun t n => atCut s L t n b) := by
  have lo : b.val.startTrim.val≤100*s.δ := by
    have := w.facts
    have := b.val.startTrim.isLt
    omega
  let p : Tape α M D d → Tape α M D d → Prop :=
    fun _ v => slabAt b L v ∧ b.val.kind.hard
  have r : Bilateral p := Bilateral.right ((slab_at b L).map (fun x => x ∧ b.val.kind.hard))
  apply (((Arc.left (Probe.gap r)).two (Arc.limit (100*s.δ-b.val.startTrim.val)) And).before).congr
  intro t i
  apply propext
  constructor
  · rintro ⟨n,_,⟨u,v,rfl,k,yes,h⟩,q⟩
    have := Int.ofNat_inj.mp (show (headAt u:Int)=n from k)
    exact ⟨u,v,rfl,yes,h,by omega⟩
  · rintro ⟨u,v,rfl,yes,h,k⟩
    exact ⟨headAt u,by omega,⟨u,v,rfl,rfl,yes,h⟩,by omega⟩

theorem marked (w : Wide s d L) (ha : Listed α) (hm : Listed M) (hd : Listed D) :
    Marked (ends (α:=α) (M:=M) (D:=D) (d:=d) s L) := by
  apply (Marked.exists_of (q:=atCut s L) (Basis.listed d ha hm hd) (at_basis w)).congr
  intro t i
  apply propext
  constructor
  · rintro ⟨b,u,_,e,⟨k,a,rfl⟩,h,v⟩
    exact ⟨u,b.actual k,⟨e,a,h⟩,v⟩
  · rintro ⟨u,f,⟨e,a,h⟩,v⟩
    exact ⟨Basis.erase f,u,_,e,⟨f.copies,a,rfl⟩,h,v⟩

theorem limit (w : Wide s d L) (ha : Listed α) (hm : Listed M) (hd : Listed D) :
    Probe (fun (t : Tape α M D d) i => i<lastBound s L t) := by
  apply (((marked w ha hm hd).map Not).probe).iff
  intro t i
  by_cases e : ∃ u f, Closes L t u f
  · obtain ⟨u,f,h⟩ := e
    rw [last h]
    have := h.within w
    constructor
    · rintro ⟨_,b⟩;exact Nat.lt_of_not_ge (fun v => b ⟨_,_,h,v⟩)
    · intro a
      refine ⟨by omega,?_⟩
      rintro ⟨_,_,k,l⟩
      rw [k.same h] at l
      omega
  rw [whole _ e]
  exact ⟨fun k => Nat.lt_succ_of_le k.1,fun k => ⟨Nat.le_of_lt_succ k,
    fun ⟨_,_,u,_⟩ => e ⟨_,_,u⟩⟩⟩

end lastBound

def Almanac.canonical (T : Action α M V) (R : Raw α g) (C : Code α M)
    (w : Wide s g.d L) (ha : Listed α) (hm : Listed M) (hd : Listed D)
    (P : Tiling s) : Almanac T R s C L D :=
  ⟨w,ha,hm,hd,P,fun t => headAt t,Observable.position (Sample.positive _),
    lastBound s L,fun t _ => lastBound.within t w,lastBound.limit w ha hm hd⟩

end
end GSH.Mixed.Cold

