module

public import GSH.Mixed.Geom.PanelLetters

@[expose] public section

/-! Exact explicit presence even when arbitrarily many port
operations are co-located or a stamp is the unit product. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L d : Nat} {T : Action α M V}
  {t u v : Tape α M D d} {f : Frame α M D d} {i j x z : Nat}

namespace Tape

def Touches : Tape α M D d → Nat → Prop
  | [], _ => False
  | .letter _ :: _, 0 => False
  | .letter _ :: v, x+1 => Touches v x
  | .input .. :: v, x => Touches v x
  | .output .. :: v, x => Touches v x
  | .mark :: v, x => x=0 ∨ Touches v x
  | .stamp _ :: v, x => x=0 ∨ Touches v x

theorem touches_append (u v : Tape α M D d) (x : Nat) :
    Touches (u++v) x ↔ Touches u x ∨ ∃ j, headAt u+j=x ∧ Touches v j := by
  induction u generalizing x with
  | nil => simp [Touches,headAt,letters]
  | cons s u ih =>
    cases s <;> cases x <;>
      simp [Touches,headAt,letters,List.filterMap_cons,Symbol.literal,Nat.succ_add] at * <;>
      simp [ih,Symbol.literal]

theorem Touches.left (h : Touches u x) (v : Tape α M D d) : Touches (u++v) x :=
  (touches_append _ _ _).mpr (Or.inl h)

theorem Touches.right (h : Touches v x) (u : Tape α M D d) :
    Touches (u++v) (headAt u+x) :=
  (touches_append _ _ _).mpr (Or.inr ⟨x,rfl,h⟩)

@[simp] theorem touches_plain (w : Word α) (x : Nat) : ¬Touches (plain w : Tape α M D d) x := by
  induction w generalizing x with
  | nil => exact id
  | cons a w ih =>
    cases x with
    | zero => exact id
    | succ x => exact ih x

theorem scan_clear (T : Action α M V) (a : α) (z : Option M)
    (t : Tape α M D d) (x : Nat) :
    (((scan T z t).1[x]?).getD (a,some T.unit)).2=none ↔
      x<headAt t ∧ ¬Touches t x ∧ (x=0 → z=none) := by
  induction t generalizing z x with
  | nil => simp [scan,headAt,letters]
  | cons s t ih =>
    cases s <;> cases x <;>
      simp [scan,Touches,ih,headAt,letters,List.filterMap_cons,Symbol.literal,Gap.empty_iff] at *

theorem base_clear (T : Action α M V) (a : α) (t : Tape α M D d) (x : Nat) :
    (base T a t x).2=none ↔ x<headAt t ∧ ¬Touches t x := by
  simpa [base,decorated] using scan_clear T a none t x

theorem signal_clear (T : Action α M V) (a : α) (t : Tape α M D d) (x : Nat) :
    (signal T a t x).2=none ↔ x<headAt t ∧ ¬Touches t x ∧ ¬bridge T a t x := by
  unfold signal
  split <;> simp_all [base_clear]

end Tape
end
end GSH.Mixed.Geom
