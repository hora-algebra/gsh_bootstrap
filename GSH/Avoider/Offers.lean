module

public import GSH.Avoider.Local

@[expose] public section

/-!
The quantifier order of the fixed bound before the exponent.
The finite trial construction supplies Offers. The controller
and the language-theoretic extraction are independent of how the
trial data are built.
-/
set_option autoImplicit false
namespace GSH.Avoider

def power {α : Type} (u : Word α) : Nat → Word α
  | 0 => []
  | m+1 => power u m ++ u

def avoid (α : Type) (d m : Nat) : Lang α := fun w =>
  ∀ u : Word α, 1≤u.length → u.length≤d → ∀ x y : Word α, w≠x++(power u m++y)

def Offers : Prop :=
  ∀ {α M V : Type}, Nonempty α → Listed α → Listed M → Listed V →
  ∀ T : Action α M V,
    (∀ x y z, T.mul (T.mul x y) z=T.mul x (T.mul y z)) →
    (∀ x y, ∃ z, T.plus x z=y) →
    ∃ d : Nat, 0<d ∧ ∀ m, 0<m → ∃ s D, Inputs (avoid α d m) T s D

end GSH.Avoider
