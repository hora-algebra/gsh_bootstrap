module

public import GSH.Mixed.Maximal

@[expose] public section

/-!
After removing the two fringes of a gap, none of the remaining
hard supports can meet its interior. A high region can be tiled
in this interior without relying on support tests at a public cut.
-/
set_option autoImplicit false
namespace GSH.Mixed.Layout.Selected
open Barrier
variable {g : RawScale} {N : Nat} {W : Layout g N}
  {xs : List Barrier} {u v p : Nat} {a : Barrier}
  (s : W.Selected W.barriers xs)
include s

theorem bounds (used : a ∈ xs) : a.Sized g N :=
  W.sized a (s.sub.subset used)

theorem interior
    (gap : ∀ b, b ∈ xs → b.hi ≤ u ∨ v ≤ b.lo)
    (member : a ∈ W.barriers)
    (left : u+13*g.G < a.hi) (right : a.lo+13*g.G < v)
    (endBound : v ≤ N) : False := by
  have present : a ∉ xs := by
    intro used
    have := gap _ used
    omega
  have small : a.bulky=false := by
    cases h : a.bulky with
    | false => rfl
    | true => exact False.elim (present (s.allBig _ member h))
  have narrow := (W.sized a member).narrow small
  have far : ∀ b, b ∈ xs → Separate g a b := by
    intro b used
    have := gap _ used
    unfold Separate
    omega
  have offer : W.Offers (.low a) := by
    refine ⟨member,?_⟩
    intro _
    exact ⟨by unfold Exterior; omega,fun b big yes => far _ (s.allBig b big yes)⟩
  rcases s.close _ member offer with used|⟨b,used,no⟩
  · exact present used
  · exact no (far _ used)

theorem clear
    (gap : ∀ b, b ∈ xs → b.hi ≤ u ∨ v ≤ b.lo)
    (endBound : v ≤ N) (left : u+13*g.G ≤ p) (right : p+33*g.G ≤ v) :
    W.Offers (.high p) := by
  refine ⟨by omega,?_⟩
  intro a member
  by_cases before : a.hi ≤ p
  · exact Or.inl before
  by_cases after : p+20*g.G ≤ a.lo
  · exact Or.inr after
  exact False.elim (s.interior gap member (by omega) (by omega) endBound)

theorem original_order : xs.Pairwise (Ordered g) :=
  W.ordered.sublist s.sub

end GSH.Mixed.Layout.Selected
