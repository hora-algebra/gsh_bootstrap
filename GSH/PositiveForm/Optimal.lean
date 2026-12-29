import GSH.PositiveForm.Width
import GSH.Synthesis.Compiler
import GSH.Solution

/-!
# Sharp normal form

Regularity is equivalent to being a finite union of intersections of two
positive sides with a shared dictionary. Two is the optimal universal bound
on the number of sides in each term.
-/

set_option autoImplicit false
namespace GSH
open PositiveForm

variable {A : Type} {L : Lang A}

/-- Every language expressible in the generalized grammar is regular. -/
theorem regular_of_bound {n : Nat} (h : AtMost n L) : Regular L := by
  obtain ⟨e,_,rfl⟩ := h
  exact Synthesis.regular e

theorem regular_iff_one (ha : Listed A) (L : Lang A) : Regular L ↔ AtMost 1 L :=
  ⟨generalized_star_height ha L, regular_of_bound⟩

private theorem intersection_height (D : List (Word A)) (t : List (Side A)) :
    AtMost 1 (fun w => ∀ s ∈ t, side D s w) := by
  induction t with
  | nil =>
    have eq : (fun w => ∀ s ∈ ([] : List (Side A)), side D s w) =
        neg (fun _ => False) := by
      apply GSH.ext
      simp [neg]
    rw [eq]
    exact AtMost.empty.compl
  | cons s t ih =>
    obtain ⟨_,low,denotes⟩ := sideExpr_spec D s
    have curr : AtMost 1 (side D s) := ⟨_,low,denotes⟩
    have eq : (fun w => ∀ a ∈ s :: t, side D a w) =
        both (side D s) (fun w => ∀ a ∈ t, side D a w) := by
      apply GSH.ext
      simp [both]
    rw [eq]
    exact curr.inter ih

theorem regular_of_width {k : Nat} (h : AtWidth k L) : Regular L := by
  obtain ⟨D,P,_,h⟩ := h
  rw [GSH.ext h]
  exact regular_of_bound (AtMost.unionList P (fun t w => ∀ s ∈ t, side D s w)
    (intersection_height D))

theorem width_upper {k : Nat} (le : 2 ≤ k) (ha : Listed A) (reg : Regular L) :
    AtWidth k L := by
  obtain ⟨D,P,h⟩ := normal_form ha L reg
  refine ⟨D, P.map (fun p => [p.first,p.second]), ?_, ?_⟩
  · intro t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    exact le
  · intro w
    rw [h]
    constructor
    · rintro ⟨p,hp,h₁,h₂⟩
      exact ⟨[p.first,p.second],List.mem_map_of_mem hp,by simp [h₁,h₂]⟩
    · rintro ⟨t,ht,yes⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact ⟨p,hp,by simpa using yes⟩

theorem regular_iff_two_sides (ha : Listed A) (L : Lang A) :
    Regular L ↔ AtWidth 2 L :=
  ⟨width_upper (Nat.le_refl _) ha, regular_of_width⟩

theorem optimal_width (k : Nat) :
    (∀ {A : Type}, Listed A → ∀ L : Lang A, Regular L → AtWidth k L) ↔ 2 ≤ k := by
  constructor
  · intro h
    exact width_lower (h ⟨[false,true],by intro b; cases b <;> simp⟩ _ even_regular)
  · exact fun le _ ha _ reg => width_upper le ha reg

end GSH
