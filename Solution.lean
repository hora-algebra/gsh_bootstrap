module

public import GSH.Registry.Bridge
public import GSH.Solution

public section

/-! The upper bound and sharpness in the Challenge vocabulary. -/

set_option autoImplicit false

universe u

open OAI.GeneralizedStarHeight

namespace GSH.Registry

/-- Every regular language over a finite alphabet has generalized star height at most one. -/
theorem height_one {Alphabet : Type u} [Finite Alphabet]
    (L : Language Alphabet) (hL : L.IsRegular) : HasHeightAtMost L 1 := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Alphabet
  rw [Comparison.height_iff e.symm]
  exact GSH.generalized_star_height (Comparison.listed (Fin n)) _
    ((Comparison.regular_iff e.symm L).mp hL)

/-- The upper bound is attained over the one-letter alphabet. -/
theorem height_one_optimal : ∃ L : Language Unit, L.IsRegular ∧
    HasHeightAtMost L 1 ∧ ¬ HasHeightAtMost L 0 := by
  exact Comparison.unary_sharp

end GSH.Registry
