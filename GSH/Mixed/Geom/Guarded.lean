module

public import GSH.Mixed.Geom.MoveGuard

@[expose] public section

/-! The raw high exterior guard implies the exception needed
in SharedSites. A receiving suffix may be missing an active
record. What must be checked geometrically is the coordinate
of its output, the reach of the guard, and, only for a forced
record, how early its pure stretch begins. -/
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
variable {a c n m : Nat} {y : Run α → Prior → D}
  {B : Panel K w T A.text} {U : Port A.text (a+i)}

structure Recorded (B : Panel K w T A.text) (U : Port A.text (a+i)) : Prop where
  atStop : U.x=B.stop
  status : U.k=B.frame.kind
  offset : U.j=B.frame.endTrim
  data : U.data=B.data
  after : U.rest=B.rest

namespace Recorded
variable (h : Recorded B U)
include h

theorem active : B.frame.kind≠.passive := h.status ▸ U.active

theorem covered (phase : OffsetCovariant R)
    (hit : broken T R s A.text (a+i)) (size : L≤80*g.base)
    (literal : B.LiteralEnd) (early : U.forced → B.start+1≤a+180*s.R) :
    Covered A a i U := by
  have installed := B.installed rfl size h.active
  have look := literal.natural h.active size
  have := look.bounds
  have := h.atStop
  have := U.lower
  have := U.upper
  have e := hit.separate look.broken A.space (by omega) (by omega)
  constructor
  · have off := congrArg (fun z => ordinaryOffset R A.observed z (100*s.R)) e
    rw [off,look.ordinary phase]
    unfold Port.place
    rw [h.atStop,h.offset,h.after,Nat.min_eq_left literal.delay]
    exact e.symm
  · intro forced
    have endAt : A.ends.br (atCenter B.left B.frame B.rest)=a+i := by
      have q := installed.full
      have br : broken T R s A.text (A.ends.br (atCenter B.left B.frame B.rest)) :=
        (Tape.center.br installed.center).1
      unfold Panel.stop at *
      exact br.separate hit A.space (by omega) (by omega)
    refine ⟨B.start+1,early forced,?_⟩
    rw [←endAt]
    exact installed.low

theorem guarded (phase : OffsetCovariant R)
    (hit : broken T R s A.text (a+i)) (size : L≤80*g.base)
    (actual : B.Actual y) (bare : Bare R w c (c+n) m) (short : m≤g.period)
    (late : 110*s.R≤i) (inside : i+m*g.d+5*g.d≤n)
    (locate : B.date+a=c+B.stop)
    (begins : U.forced → B.edge≤c+170*s.R) :
    Covered A a i U := by
  have := h.atStop
  have := U.lower
  have := U.upper
  have := A.space.facts
  have := B.ok.inner
  have := B.ok.run.small
  have := B.leave
  have := B.frame.endTrim.isLt
  have safe := bare.safe K B.ok.run short (by omega) (by omega)
  apply h.covered phase hit size (actual.literal h.active safe.local_clear)
  intro forced
  have := B.relation
  have := begins forced
  omega

end Recorded

theorem from_actual (e : A.text=K.project w T y) (U : Port A.text (a+i)) :
    ∃ B : Panel K w T A.text, B.Actual y ∧ Recorded B U := by
  obtain ⟨B,h,eq,st,off,d,after⟩ := Panel.at_port e U
  exact ⟨B,h,eq,st,off,d,after⟩

end
end GSH.Mixed.Geom
