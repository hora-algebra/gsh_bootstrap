module

public import GSH.Mixed.Geom.ShortCost

@[expose] public section

/-! The side of a complete support agrees with the side of
its slot. A central slot is later than the nominal visit, and
there is no intervening default visit. -/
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

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ j)
include h

theorem west (act : U₀.Actual y) (early : U₀.run.hi<a) :
    U₀.stop≤j+110*s.R ∧ U₀.nominalStop<K.coord w b := by
  have last := h.high.earlier act early h.room
  refine ⟨?_,last.2⟩
  have := U₀.geometry
  have := A.space.facts
  rcases h.motion with near|⟨F,motion,onset⟩
  · omega
  have lo : U₀.run.hi<F.lo+2*g.d := by
    apply Nat.lt_of_not_ge
    intro opposite
    have := K.wide
    have := g.positive
    have := U₀.ok.run.extent (by omega)
    have := motion.live
    have := motion.past
    have := motion.support.offset
    have same := U₀.ok.run.unique motion.support (by omega)
    rw [same] at early
    omega
  have := h.start
  have := U₀.leave
  have := U₀.ok.inner
  have := (h.high.west_date act early).1
  omega

theorem early_slot (act : U₀.Actual y) (active : U₀.frame.kind≠.passive)
    (early : U₀.run.hi<a) :
    slot s U₀.left U₀.frame<j := by
  have := (h.west act early).1
  have cap := (U₀.installed (A:=A) rfl h.fit active).geometry.2.2.1
  change _=U₀.stop at cap
  have := A.space.facts
  have := A.space.large
  omega

theorem east (act : U₀.Actual y) (active : U₀.frame.kind≠.passive)
    (late : b<U₀.run.lo) :
    (K.coord w b:Int)<U₀.nominalStart ∧ j<halt s U₀.left U₀.frame ∧
      j<slot s U₀.left U₀.frame := by
  have endAt := h.high.later act late
  have := h.endAt
  have := U₀.geometry
  have geom := (U₀.installed (A:=A) rfl h.fit active).geometry
  unfold Panel.start at *
  omega

theorem central (cross : Crossing P U₀ a b) :
    Ramp A j U₀.left U₀.frame U₀.rest := by
  have := h.endAt
  have := cross.inside
  have := A.space.facts
  have active : U₀.frame.kind≠.passive := cross.central.active
  refine (U₀.installed (A:=A) rfl h.fit active).direct h.site h.live
    (show j≤U₀.stop by omega) (show U₀.start≤j+200*s.R from ?_)
  rcases h.motion with near|⟨F,motion,onset⟩
  · omega
  have e := cross.central.on_left motion
  subst F
  have := cross.crosses.source
  have := U₀.geometry
  have := U₀.ok.run.offset
  have := U₀.ok.run.small
  omega

theorem side (act : U₀.Actual y) (active : U₀.frame.kind≠.passive) :
    (U₀.run.hi<a ∧ slot s U₀.left U₀.frame<j) ∨
    (b<U₀.run.lo ∧ j<slot s U₀.left U₀.frame) ∨
    (Crossing P U₀ a b ∧ j<slot s U₀.left U₀.frame) := by
  rcases h.classify act active with left|right|through
  · exact Or.inl ⟨left,h.early_slot act active left⟩
  · exact Or.inr (Or.inl ⟨right,(h.east act active right).2.2⟩)
  exact Or.inr (Or.inr ⟨through,(h.central through).boundary.2.1⟩)

end HighOrigin
end
end GSH.Mixed.Geom
