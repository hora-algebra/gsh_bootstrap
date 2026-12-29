module

public import GSH.PortLists.Subsequent

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace Dossier.Approved
variable (e : Approved J E S t a c i j k o d)
include e

theorem elapsed_at_target (ord : d.plan.mode≠Pay.Mode.terminalV) : 0<S.span F t j := by
  have y : S.first<S.position t j := Nat.lt_of_le_of_lt
    (bounds S.past t k).1 (e.reach.ord (e.plan ▸ ord)).2.2.1
  rw [span,capElapsed,ite_eq_left e.toPortIssue.valid]
  exact Nat.lt_min.mpr ⟨Nat.lt_trans p.L.age p.L.window,elapsed_pos y⟩

theorem low_plan (right : c.kind.right) :
    d.plan=.low c.saved.right.packet.plan 0 c.saved.right.packet.plan.goal := by
  rw [e.plan]
  have x := e.low
  rw [J.low_own e.opening,ite_eq_left right] at x
  split at x
  · contradiction
  rw [Almanac.askV,billV] at x
  split at x
  · cases x;rfl
  contradiction

theorem tall {u : LowPlan p M V} {m : Nat} (plan : d.plan=.low u 0 (.orbit m)) :
    0<m := by
  have z : o.plan=.low u 0 (.orbit m) := e.plan.symm.trans plan
  have ord := (e.reach.ord (by rw [z];nofun)).2.2
  have u0 := ord.2.2.1
  rw [z] at u0
  change Pay.Goal.points _ _ _ _ _ (.orbit m) at u0
  apply Classical.byContradiction
  intro small
  have low := Nat.eq_zero_of_not_pos small
  rw [low] at u0
  exact Nat.ne_of_lt ord.1 u0.2.2

theorem ready (right : c.kind.right) : S.admitted F t j d.plan := by
  have ot := e.elapsed_at_target
  have lt := e.low_plan right
  rw [admitted,lt]
  rw [lt] at ot
  cases z : c.saved.right.packet.plan.goal with
  | terminal => rfl
  | orbit m =>
    rw [z] at ot lt
    exact decide_eq_true ⟨ot nofun,by simpa using e.tall lt⟩
  | general m n =>
    rw [z] at ot
    exact decide_eq_true (ot nofun)

end Dossier.Approved

end
end GSH.Mixed.Cold

