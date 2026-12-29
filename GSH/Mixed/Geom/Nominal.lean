module

public import GSH.Mixed.Geom.SideDisplace

@[expose] public section

/-! Retained aligned coordinates and the literal phase on the
guarded part of a complete arm. -/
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

structure Translated (U : Panel K w T t) (a c : Nat) : Prop where
  fixed : U.erased=0
  starts : U.start+a=c+U.first
  stops : U.stop+a=c+U.date

namespace Translated
variable (h : Translated U a c)
include h

theorem positions : U.nominalStart+a=(c:Int)+U.run.start R ∧
    U.nominalStop+a=c+U.run.stop R ∧ U.last+a=c+U.run.hi := by
  have := U.enter
  have := U.leave
  have := U.point
  have := h.starts
  have := h.stops
  unfold Panel.nominalStart Panel.nominalStop
  omega

theorem phase : U.phase=atGap U.run a c := by
  have := h.stops
  have := U.relation
  unfold Panel.phase atGap
  congr 1
  omega

end Translated

namespace HighMeeting
variable (h : HighMeeting K w n a b n₂) (act : U.Actual y)
include h act

theorem west (early : U.run.hi<a) (reach : n+5*g.d≤U.run.hi) :
    Translated U a (K.coord w b) := by
  have := U.leave
  have := U.ok.inner
  have := U.ok.run.small
  have := U.frame.endTrim.isLt
  have := (h.west_date act early).2 (by omega)
  obtain ⟨d,m,bare,short,inner⟩ := h.coverL
  have := g.positive
  have := K.wide
  have low := bare.near_end U.ok.run (k:=2*g.d) (by omega) (by omega) (by omega)
  have fixed : U.erased=0 := Plan.del_lt (show U.run.count R<g.period by omega)
  have advance := U.advance
  rw [fixed,Nat.zero_mul] at advance
  have := U.relation
  exact ⟨fixed,by omega,by omega⟩

theorem east (late : b<U.run.lo) (reach : U.run.lo+5*g.d≤n₂) :
    Translated U b (K.coord w b) := by
  have := U.enter
  have := U.ok.run.offset
  have := U.ok.run.small
  have := U.frame.startTrim.isLt
  have := (h.east_start act late).2 (by omega)
  obtain ⟨d,m,bare,short,inner⟩ := h.coverR
  have := g.positive
  have := K.wide
  have low := bare.near_start U.ok.run (k:=2*g.d) (by omega) (by omega) (by omega)
  have fixed : U.erased=0 := Plan.del_lt (show U.run.count R<g.period by omega)
  have advance := U.advance
  rw [fixed,Nat.zero_mul] at advance
  have := U.relation
  exact ⟨fixed,by omega,by omega⟩

theorem earlier (early : U.run.hi<a) (room : n+5*g.d≤a) :
    U.last<K.coord w b ∧ U.nominalStop<K.coord w b := by
  have := g.positive
  have := U.leave
  have := U.point
  have := U.geometry
  have := U.ok.run.small
  have := U.ok.inner
  have := (h.west_date act early).1
  omega

theorem later (late : b<U.run.lo) : (K.coord w b:Int)<U.nominalStart := by
  have long := h.long
  have := Nat.le_mul_of_pos_right (1502*g.base) g.positive
  have := K.scales
  have := g.positive
  have := U.enter
  have := U.geometry
  have := U.ok.run.offset
  have := U.frame.startTrim.isLt
  have := (h.east_start act late).1
  unfold Panel.nominalStart at *
  omega

end HighMeeting
end
end GSH.Mixed.Geom
