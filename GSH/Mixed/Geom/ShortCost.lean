module

public import GSH.Mixed.Geom.HighOrigin

@[expose] public section

/-! Cost margins used to transfer detector ranges across the
contact. The exact first site may be absent. The bound then
applies up through the chart stop. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}

namespace Approach
variable (h : Approach A j c)
include h

theorem vacant (late : j+2*s.δ≤i) (before : i≤c) (live : i<A.stop) :
    ¬A.line.site i := by
  have := A.space.facts
  have := A.space.large
  rcases h with close|⟨a,b,lo,hi,low⟩
  · omega
  exact A.vacant low (by omega) (by omega) live

theorem cost : A.cost (min c A.stop)≤A.cost j+42*s.δ := by
  have none : ∀ i, j+2*s.δ≤i → i<c → ¬A.line.site i ∨ A.stop≤i := by
    intro i late before
    by_cases live : i<A.stop
    · exact Or.inl (h.vacant late (Nat.le_of_lt before) live)
    omega
  have low (i : Nat) (lo : j+2*s.δ≤i) (hi : i<min c A.stop) : ¬A.line.site i :=
    (none i lo (by omega)).resolve_right (by omega)
  have bound := GSH.Recall.Line.quiet (δ:=s.δ) low
  have first := A.line.at_most s.δ (show j≤j+2*s.δ by omega)
  rw [A.bounded,Nat.min_eq_left (Nat.min_le_right c A.stop)] at bound
  unfold Timeline.cost
  omega

end Approach

theorem Timeline.offer_cost (A : Timeline T R s C L D) (c : Nat) (bit : θ≤s.g) :
    A.cost (A.offer c θ)≤A.cost c+42*s.δ := by
  have := A.space.large
  have := s.large
  have endAt := A.line.ending (δ:=s.δ) (b:=2*s.δ) c (GSH.Sites.front s c θ)
    (by unfold GSH.Sites.front;omega)
  have := A.line.wait_cost s.δ (GSH.Sites.front s c θ)
  unfold cost offer
  omega

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ j)
include h

theorem short (bit : θ≤s.g) :
    A.cost (A.offer (K.coord w b) θ)≤A.cost j+84*s.δ := by
  have cost := h.approach.cost
  have := A.offer_cost (K.coord w b) bit
  have within : A.offer (K.coord w b) θ≤A.stop := (GSH.Recall.search _ _ _).upper
  by_cases early : K.coord w b≤A.stop
  · rw [Nat.min_eq_left early] at cost
    omega
  rw [Nat.min_eq_right (Nat.le_of_not_ge early)] at cost
  have := A.cost_mono within
  omega

theorem vacant (late : j+2*s.δ≤i) (before : i≤K.coord w b)
    (live : i<A.stop) : ¬A.line.site i := h.approach.vacant late before live

end HighOrigin
end
end GSH.Mixed.Geom
