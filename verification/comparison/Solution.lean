import Bridge
import GSH.Solution

/-! Upper and lower bounds in the formulation of the OpenAI library. -/
set_option autoImplicit false
universe u
open OAI.GeneralizedStarHeight

/-- The alphabet can be in any universe. -/
theorem height_one {Alphabet : Type u} [Finite Alphabet]
    (L : Language Alphabet) (hL : L.IsRegular) : HasHeightAtMost L 1 := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Alphabet
  rw [Comparison.height_iff e.symm]
  exact GSH.generalized_star_height (Comparison.listed (Fin n)) _
    ((Comparison.regular_iff e.symm L).mp hL)

/-- The universal bound is sharp even at the alphabet with a single letter. -/
theorem height_one_optimal : ∃ L : Language Unit, L.IsRegular ∧
    HasHeightAtMost L 1 ∧ ¬ HasHeightAtMost L 0 := Comparison.unary_sharp

#check height_one
#check height_one_optimal
#print axioms height_one
#print axioms height_one_optimal
#print axioms Comparison.regular_iff
#print axioms Comparison.height_iff
