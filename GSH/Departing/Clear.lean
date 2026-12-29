module

public import GSH.Mixed.Geom.StripGuard

@[expose] public section

/-! A distant mark on the sending side cannot be
suppressed. An active western output has already been
passed and every other active output lies well in front. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior}
  {i j x z a b c n n₂ d k r len q : Nat}
  {y : Run α → Prior → D} {P : Pins K}
  {W : Cold.Almanac T R s C L D} {step : Int}

open Tape GSH.Mix.Runs


namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ i)
include h

theorem no_near_compulsory (far : i+120*s.R≤r) (before : r≤K.coord w b+s.δ) :
    ¬ Survey.blocked W A.text r := by
  rintro ⟨j,ok,hit,l,r'⟩
  obtain ⟨x,status,trim,entry,tail,out,right,_,atGap⟩ :=
    Tape.compulsory.exact hit ok A.space
  obtain ⟨U,act,e,st,_,_,_⟩ := Panel.at_out h.text out
  have live : U.frame.kind≠.passive := by
    rw [←st]
    exact (Kind.sides _).mpr (Or.inr right)
  have := A.space.facts
  have := A.space.room
  have := A.space.align
  have := trim.isLt
  have := K.scales
  have := h.fit
  have := A.space.large
  have := A.space.long
  unfold locate at atGap
  rcases h.classify act live with earlier|later|central
  · have := h.west act earlier
    omega
  · have := (h.east act live later).1
    have := U.geometry
    have wide : U.start+L≤U.stop := (U.installed (A:=A) rfl h.fit live).wide
    omega
  have := central.inside
  omega


end HighOrigin
end
end GSH.Mixed.Geom
