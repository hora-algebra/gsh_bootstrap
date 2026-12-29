module

public import GSH.Bidding.Staff
public import GSH.Mixed.Pace

@[expose] public section

/-! Even when the incoming history has paid several endpoints,
elapsed cost is bounded by the number of blocks, up to the two
partial steps. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {P Q : Line} {n₀ m₀ : Nat}

theorem capped (P : Line) (d i : Nat) :
    P.clock d (min i P.bound)=P.clock d i := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases e : i<P.bound
    · rw [Nat.min_eq_left e]
    have pick : min i P.bound ≤ P.pick i := (search _ _ _).lower
    have z : P.tick d i=0 := ite_eq_right (by omega)
    rw [Nat.min_eq_right (by omega)] at ih
    rw [Nat.min_eq_right (by omega),Line.clock_succ,z,Nat.add_zero,ih]

structure Speed (P : Line) (d : Nat) : Prop where
  step : ∀ j, P.clock d (P.next j)≤P.clock d j+100*d

theorem speed (metric : P.Measured d q) (w : Journal A M Y b) :
    Speed (Journal.route P w) d := by
  let Q := Journal.route P w
  refine ⟨fun j => ?_⟩
  change Q.clock d (Q.next j)≤Q.clock d j+100*d
  by_cases live : j<Q.bound
  · have ord : Q.next j ≤ Q.ordinary j := by
      rw [Line.next,ite_eq_left live]; exact Nat.min_le_left _ _
    have a := Q.ordered d ord
    have b : Q.clock d (Q.ordinary j) ≤ Q.clock d (Q.probe j+Q.delay)+40*d :=
      Q.wait_cost d _
    have c : Q.clock d (Q.probe j) ≤ Q.clock d (Q.theta j)+40*d :=
      Q.wait_cost d _
    have x := Q.at_most d (x:=j) (y:=Q.theta j) (Nat.le_of_lt (Q.ahead j))
    have y := Q.at_most d (x:=Q.probe j) (y:=Q.probe j+Q.delay) (by omega)
    have f : Q.theta j≤j+2*d := metric.front j
    have e : Q.delay=5*d := metric.delay
    omega
  rw [← capped Q d (Q.next j),← capped Q d j]
  have := Q.next_adv j
  rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
  omega

namespace Speed
variable (metric : Speed P d)
include metric

theorem remaining : P.clock d (P.chart.step (P.pick 0) (block P i))≤P.clock d i+100*d := by
  generalize k : block P i = u
  cases u with
  | zero =>
    rw [Chart.step_zero]
    have := P.wait_cost d 0
    rw [Line.clock_zero] at this
    omega
  | succ u =>
    have lo := P.lt_label.mp (show u<block P i by omega)
    rw [Chart.step_succ]
    rw [show P.chart.next=P.next from rfl]
    have := P.ordered d lo.1
    have := metric.step (P.chart.step (P.pick 0) u)
    omega

theorem travel (n : Nat) :
    P.clock d (P.chart.step i n)≤P.clock d i+100*(n*d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Chart.step_succ,Nat.succ_mul n d,show P.chart.next=P.next from rfl]
    have := metric.step (P.chart.step i n)
    omega

theorem within (near : block P j≤block P i+h) :
    P.clock d j≤P.clock d i+100*(h*d)+100*d := by
  have ev := P.label_le.mp near
  have w := P.ordered d (show min j P.bound≤P.chart.step (P.pick 0) (block P i+h) by omega)
  rw [capped,Chart.step_add] at w
  have := metric.travel (i:=P.chart.step (P.pick 0) (block P i)) h
  have := metric.remaining (i:=i)
  omega

end Speed

end
end GSH.Bidding
