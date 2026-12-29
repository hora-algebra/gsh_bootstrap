module

public import GSH.Mixed.Screening

@[expose] public section

/-!
Number of visited gaps in (r,i], capped at a fixed bound.
One extra arrival is added at the end of a shortened step.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

variable {good : Tape α M D d → Prop} {P : Tape α M D d → Line}
    {δ : Nat} {t : Tape α M D d} {i j k m : Nat}

def capBlocks (good : Tape α M D d → Prop) (P : Tape α M D d → Line)
    (n : Nat) (t : Tape α M D d) (i j : Nat) :=
  if good t then min n (block (P t) j - block (P t) i) else 0

theorem Progression.capped (h : Progression good P δ) (n : Nat) :
    Arc (capBlocks good P n) := by
  apply ((Arc.literal h.regular).two (h.attended.including h.symbols n)
    (fun y k => if y then k else 0)).congr
  intro t i j _ _
  unfold capBlocks
  split
  · next yes => rw [block_measured yes,block_measured yes]
  rfl

def elapsed (P : Line) (r q : Nat) :=
  block P q + (if Attend P q then 0 else 1) - block P r

theorem elapsed_pos {P : Line} {r q : Nat} (lt : r<q) :
    0<elapsed P r q := by
  have m : block P r≤block P q := P.label_mono (Nat.le_of_lt lt)
  unfold elapsed
  split
  · next yes =>
    obtain ⟨l,n,e⟩ := yes
    have b : block P q=n+1 := P.visit e l
    have n₁ : block P r≤n := Nat.le_of_not_gt fun h =>
      Nat.not_le_of_lt lt (e ▸ (P.lt_label.mp h).1)
    omega
  omega

def capElapsed (good : Tape α M D d → Prop) (P : Tape α M D d → Line)
    (n : Nat) (t : Tape α M D d) (i j : Nat) :=
  if good t then min n (elapsed (P t) i j) else 0

theorem Progression.elapsed_arc (h : Progression good P δ) (n : Nat) :
    Arc (capElapsed good P n) := by
  apply ((Arc.literal h.regular).two ((h.capped n).two h.attended.right
    (fun a k => min n (a+if k then 0 else 1))) (fun g x => if g then x else 0)).congr
  intro t i j l _
  have a : block (P t) i≤block (P t) j := (P t).label_mono l
  unfold capElapsed elapsed capBlocks
  by_cases y : good t
  · simp only [y,ite_true,true_and]
    split <;> omega
  simp [y]
end
end GSH.Mixed.Cold
