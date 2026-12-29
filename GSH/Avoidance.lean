import GSH.High.Inputs
import GSH.Late.Assembly

/-!
Theorem 6.1. For every regular language one can fix a word length
bound d before seeing the exponent m. The restriction obtained by
forbidding all m-th powers with base lengths from 1 through d has
generalized star height at most 1. Finiteness of the alphabet and of
the recognizer is expressed by list enumeration.
-/
set_option autoImplicit false
namespace GSH
open Avoider

theorem offers : Offers :=
  High.high_offers (fun _ T n l h => High.hasLate T n l h)

variable {α Q M : Type}

/-- The uniform version for products, with arbitrary acceptance sets. -/
theorem product_avoidance (prod : Word α → M) (mul : M → M → M)
    (append : ∀ u v, prod (u++v)=mul (prod u) (prod v))
    (ha : Listed α) (hm : Listed M) :
    ∃ d : Nat, 0<d ∧ ∀ m, 0<m → ∀ F : M → Prop,
      AtMost 1 (both (avoid α d m) (fun w => F (prod w))) :=
  monoid_first prod mul append ha hm offers

theorem machine_avoidance (C : Machine α Q) (ha : Listed α) (hq : Listed Q) :
    ∃ d : Nat, 0<d ∧ ∀ m, 0<m → ∀ F : Q → Prop,
      AtMost 1 (both (avoid α d m) (fun w => F (C.run w))) :=
  d_first_all C ha hq offers

theorem d_first (ha : Listed α) (L : Lang α) (reg : Regular L) :
    ∃ d : Nat, 0<d ∧ ∀ m, 0<m → AtMost 1 (both (avoid α d m) L) := by
  obtain ⟨Q,C,hq,rfl⟩ := reg
  exact Avoider.d_first C ha hq offers

end GSH
