module

public import GSH.High.Early
public import GSH.High.Scalar
public import GSH.Stages.Finite
public import GSH.LocalChoice

@[expose] public section

/-!
All primary alphabets are finite before the integer layout starts.
The number of possible row lists may depend on n. The bound on the
number of candidate words in an individual row does not.
-/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}

variable {D : Type} {m : Nat}

abbrev Letters (M : Type) := M × Bool
abbrev Vector (M : Type) (n : Nat) := Trial.Tape (M × Bool) n
abbrev Rows (M : Type) (n m : Nat) :=
  {r : ∀ j : Family n, Piece M j → Prop // ∀ j, GSH.Small (rowLimit m) (r j)}

structure Primary (M V D : Type) (n m : Nat) where
  claim : Claim M V
  tail : Bool
  front : Vector M n
  bit : Bool
  rows : Rows M n m
  split : D

abbrev Report (M V D : Type) (n m : Nat) := Pair n (Primary M V D n m)
abbrev Book (A M V D : Type) (n m : Nat) (τ : Int) (k : Nat) :=
  Layout A (Primary M V D n m) n τ k

open GSH.Stages (listed_inj listed_pi)

theorem listBool : Listed Bool :=
  ⟨[false,true],by intro b;cases b <;> simp⟩

theorem listProp : Listed Prop := by
  classical
  refine ⟨[True,False],?_⟩
  intro P
  by_cases h : P
  · simp [h]
  · simp [h]

theorem listFore : Listed Forecast :=
  listed_pi (Listed.fin _) (fun _ => (Listed.fin _).opt)
theorem listHist : Listed History :=
  listed_pi (Listed.fin _) (fun _ => listFore)
theorem listPacket : Listed Packet := by
  apply listed_inj (listBool.prod ((Listed.fin _).prod ((Listed.fin _).prod listHist)))
    (fun p => (p.bit,p.index,p.rank,p.give))
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
  simp

theorem listCmd : Listed Command := by
  apply listed_inj ((Listed.fin _).prod (listFore.prod listPacket))
    (fun p => (p.u,p.W,p.packet))
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩
  simp

def emptyCmd : Command :=
  ⟨0,fun _ => none,⟨false,0,0,fun _ _ => none⟩⟩

theorem listPrior (hm : Listed M) (hv : Listed V) : Listed (Prior M V) := by
  apply listed_inj ((Listed.fin _).prod (listPacket.prod
      (listFore.prod (listed_pi hm (fun _ => hv)))))
    (fun p => (p.remaining,p.packet,p.W,p.b))
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
  simp

theorem listClaim (hm : Listed M) (hv : Listed V) : Listed (Claim M V) := by
  apply listed_inj (listCmd.prod (hv.prod (hv.prod (listHist.prod (listPrior hm hv).opt))))
    (fun p => (p.want,p.x,p.y,p.seen,p.past))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
  simp

theorem listFamily (n : Nat) : Listed (Family n) := by
  apply listed_inj ((Listed.fin n).prod listBool) (fun p => (p.h,p.late))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

theorem listRows (hm : Listed M) (n m : Nat) : Listed (Rows M n m) := by
  have idx (j : Family n) : Listed {i : Fin n // j.h.val<i.val} :=
    listed_inj (Listed.fin n) (fun p => p.val) (fun _ _ h => Subtype.ext h)
  have all (j : Family n) : Listed (Piece M j) :=
    listed_pi (idx j) (fun _ => hm.prod listBool)
  exact listed_inj (listed_pi (listFamily n) (fun j => listed_pi (all j) (fun _ => listProp)))
    Subtype.val (fun _ _ h => Subtype.ext h)

theorem listPrimary (hm : Listed M) (hv : Listed V) (hd : Listed D) (n m : Nat) :
    Listed (Primary M V D n m) := by
  have vec : Listed (Vector M n) := listed_pi (Listed.fin _) (fun _ => hm.prod listBool)
  apply listed_inj ((listClaim hm hv).prod (listBool.prod
      (vec.prod (listBool.prod ((listRows hm n m).prod hd)))))
    (fun p => (p.claim,p.tail,p.front,p.bit,p.rows,p.split))
  rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
  simp


def suffix (w : Vector M n) (j : Family n) : Piece M j := fun i => w i.val

def Applies (e : Info n (Primary M V D n m) × Info n (Primary M V D n m))
    (w : Vector M n) :=
  (∀ i : Fin n, i.val<e.1.1.h.val → w i=e.1.2.front i) ∧
  e.2.2.rows.val e.1.1 (suffix w e.1.1)

def Prescribed (R : Report M V D n m) (w : Vector M n) :=
  ∃ e, R=some e ∧ Applies e w

theorem center_bound (l : List (M × Bool)) (all : ∀ z, z∈l) (R : Report M V D n l.length) :
    GSH.Small (l.length*rowLimit l.length) (Prescribed R) := by
  cases R with
  | none => exact GSH.Small.empty (by simp [Prescribed])
  | some e =>
    have bound := (GSH.Small.all l all).prod (e.2.2.rows.property e.1.1)
    let enc := fun (w : Vector M n) => (w e.1.1.h,suffix w e.1.1)
    have iff (w) : Prescribed (some e) w ↔ Applies e w := by simp [Prescribed]
    apply bound.codes (R:=fun r w => r=enc w)
    · intro w h
      exact ⟨_,⟨trivial,((iff _).mp h).2⟩,rfl⟩
    intro r w v _ hw hv a b
    have e' := a.symm.trans b
    simp only [enc,Prod.mk.injEq] at e'
    funext i
    rcases Nat.lt_trichotomy i.val e.1.1.h.val with lt|eq|gt
    · exact (((iff _).mp hw).1 i lt).trans (((iff _).mp hv).1 i lt).symm
    · rw [Fin.ext eq]
      exact e'.1
    · exact congrFun e'.2 ⟨i,gt⟩

theorem exceptional (l : List (M × Bool)) (all : ∀ z, z∈l) (R : Report M V D n l.length) :
    ∃ ll : List (Trial.Exception (M × Bool) n),
      ll.length≤l.length*rowLimit l.length ∧ ∀ w, Prescribed R w →
        ∀ j, j≤n → ∃ e ∈ ll, e.hits j w := by
  obtain ⟨xs,bd,ok⟩ := center_bound l all R
  refine ⟨xs.map Trial.Exception.singleton,by simpa using bd,?_⟩
  intro w h j u
  exact ⟨_,List.mem_map.mpr ⟨w,ok w h,rfl⟩,Trial.Exception.single_hit _ u⟩

end GSH.High

