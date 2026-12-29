module

public import GSH.Mixed.Geom.Ages

@[expose] public section

/-! Certificate for an actual retained power straddling an
apparent continuation, with the two raw gaps possibly separated
by many pads. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b c n n₂ : Nat} {B : Group α} {P : Pins K}

structure Straddle (U : Panel K w T t) (a b : Nat) : Prop where
  length : b=a+U.erased*U.run.q
  before : U.run.lo≤a
  after : b≤U.run.hi
  source : U.nominalStart+a=(K.coord w b:Int)+U.run.start R
  offset : U.phase=atGap U.run a (K.coord w b)
  target : atGap U.run a (K.coord w b)=atGap U.run b (K.coord w b)
  split : (U.run.count R:Int)=U.run.leftAge R a+U.run.rightAge R b+U.erased

namespace Straddle
variable (h : Straddle U a b)
include h

theorem destination :
    U.nominalStop+b=K.coord w b+U.run.stop R := by
  have := h.source
  have := h.length
  have w' := U.width
  have stop : (U.run.stop R:Int)=U.run.start R+(U.run.count R:Int)*U.run.q := by
    rw [Run.stop,Run.pos,Int.natCast_add,Int.natCast_mul]
  rw [Int.sub_mul] at w'
  omega

theorem last : U.last+b=K.coord w b+U.run.hi := by
  have := h.destination
  have := U.leave
  have := U.point
  unfold Panel.nominalStop at *
  omega

theorem ages :
    ∃ z : Nat, (U.run.count R:Int)=U.run.leftAge R a+U.run.rightAge R b+z*g.period ∧
      b=a+z*g.period*U.run.q ∧ -1≤U.run.leftAge R a ∧ 0≤U.run.rightAge R b := by
  obtain ⟨z,e⟩ := U.turns
  have := g.positive
  have := K.wide
  exact ⟨z,by rw [h.split,e,Int.natCast_mul],by rw [h.length,e],
    U.ok.run.left_min h.before,U.ok.run.right_min (by omega) h.after⟩

end Straddle

theorem HighMeeting.unpadded (h : HighMeeting K w n a a n₂)
    (shifted : Shifted P w a F) (act : U.Actual y) (e : U.run=F)
    (room : n+5*g.d≤a) : Straddle U a a := by
  subst F
  have := U.ok.run.offset
  have := shifted.past
  have := shifted.live
  have count := h.right.after U.ok.run (by omega) shifted.early
  have del : U.erased=0 := Plan.del_lt (by change U.run.count R<g.period;have := K.scales;omega)
  have obs : K.coord w a+U.first=U.start+a := by
    have := act.coords
    have := U.advance
    have := U.relation
    have := U.leave
    have := U.frame.endTrim.isLt
    have := U.ok.inner
    have := U.ok.run.small
    have := U.enter
    have := U.frame.startTrim.isLt
    rw [del,Nat.zero_mul] at *
    by_cases later : a≤U.date
    · rcases act with ⟨l,r,h'⟩
      have := h'.retained (x:=a) (by omega) later
      omega
    have := h.direct_straight.fix U.date (by omega) (by have := h.long;omega)
    have := h.direct_straight.fix a h.placed (by have := h.long;omega)
    omega
  have width := U.advance
  rw [del,Nat.zero_mul] at width
  refine ⟨by rw [del,Nat.zero_mul,Nat.add_zero],by omega,shifted.live,?_,?_,rfl,?_⟩
  · have := U.enter
    unfold Panel.nominalStart
    omega
  · unfold Panel.phase atGap
    congr 1
    omega
  rw [del,Int.natCast_zero,Int.add_zero,U.ok.run.split]

theorem Group.Trace.straddle (trace : Group.Trace K w B U.prior (K.coord w (B.last R)) U.start)
    (e : U.run=B.run) : Straddle U (B.first R) (B.last R) := by
  have := trace.valid.bounds
  have := trace.valid.ages
  have := trace.valid.2
  have := trace.bounds e
  have := Group.Good.left_length B R
  refine ⟨by rw [e,trace.erased e,Group.Good.length],
    by rw [e];omega,by rw [e];omega,?_,?_,?_,?_⟩
  · rw [e];omega
  · rw [e]
    exact trace.phase e
  · rw [e]
    exact Group.phase_step trace.valid _
  rw [e,trace.erased e];omega

end
end GSH.Mixed.Geom
