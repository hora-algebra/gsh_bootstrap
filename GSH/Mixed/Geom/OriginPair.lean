module

public import GSH.Mixed.Geom.OriginSlots

@[expose] public section

/-! Unlike mates cannot be fully witnessed on opposite sides.
If a physical nominal visit lies between their slots the second
one must be the unique central support. -/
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

structure Adjoining (U Z : Panel K w T t) (y : Run α → Prior → D) : Prop where
  left : U.Actual y
  right : Z.Actual y
  active : U.frame.kind≠.passive
  later : Z.frame.kind≠.passive
  order : U.stop≤Z.start
  close : Z.nominalStart≤U.nominalStop

namespace Adjoining
variable (f : Adjoining U Z y)
include f

theorem early : U.stop<Z.stop := by
  have := Panel.long f.later
  have := g.positive
  have := K.scales
  have := f.order
  omega

theorem gap : Z.start≤U.stop+6*g.d := by
  have := U.geometry
  have := Z.geometry
  have := f.close
  omega

end Adjoining

theorem Panel.Mates.adjoin {h : Nat} (mates : U.Mates Z h x)
    (left : U.Actual y) (right : Z.Actual y) (active : U.frame.kind≠.passive)
    (later : Z.frame.kind≠.passive) : Adjoining U Z y :=
  ⟨left,right,active,later,mates.order,Int.le_trans mates.bounds.1 mates.bounds.2.1⟩

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ j)
    (joint : Adjoining U₀ Z₀ y)
include h joint

theorem not_across (left : U₀.run.hi<a) (right : b<Z₀.run.lo) : False := by
  have := (h.west joint.left left).2
  have := (h.east joint.right joint.later right).1
  have := joint.close
  omega

theorem split (lo : slot s U₀.left U₀.frame<j)
    (hi : j<slot s Z₀.left Z₀.frame) : U₀.run.hi<a ∧ Crossing P Z₀ a b := by
  have left : U₀.run.hi<a := by
    rcases h.side joint.left joint.active with early|late|center
    · exact early.1
    · exact (Nat.lt_asymm lo late.2).elim
    exact (Nat.lt_asymm lo center.2).elim
  rcases h.side joint.right joint.later with early|late|center
  · exact (Nat.lt_asymm hi early.2).elim
  · exact (h.not_across joint left late.1).elim
  exact ⟨left,center.1⟩

theorem pair :
    (U₀.run.hi<a ∧ Z₀.run.hi<a) ∨ (b<U₀.run.lo ∧ b<Z₀.run.lo) ∨
    (Crossing P U₀ a b ∧ b<Z₀.run.lo) ∨ (U₀.run.hi<a ∧ Crossing P Z₀ a b) := by
  have := g.positive
  have := K.scales
  have edge := joint.order
  have leftwest := h.high.earlier joint.right
  have east := h.high.later joint.left
  have west := h.high.earlier joint.left
  have east' := h.high.later joint.right
  have := U₀.geometry
  have := Z₀.geometry
  rcases h.classify joint.left joint.active with earlier|later|center
  · rcases h.classify joint.right joint.later with left|right|through
    · exact Or.inl ⟨earlier,left⟩
    · exact (h.not_across joint earlier right).elim
    exact Or.inr (Or.inr (Or.inr ⟨earlier,through⟩))
  · have := east later
    have := U₀.bounds
    rcases h.classify joint.right joint.later with left|right|through
    · have := leftwest left h.room;have := Z₀.bounds;omega
    · exact Or.inr (Or.inl ⟨later,right⟩)
    have := through.inside
    omega
  have := center.inside
  rcases h.classify joint.right joint.later with left|right|through
  · have := leftwest left h.room;have := Z₀.bounds;omega
  · exact Or.inr (Or.inr (Or.inl ⟨center,right⟩))
  have := through.inside
  omega

end HighOrigin
end
end GSH.Mixed.Geom
