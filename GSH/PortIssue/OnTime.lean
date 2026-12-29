module

public import GSH.PortIssue.Approved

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
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}


structure OnTime (E : Ledger F) (w : Journal A M (Record D M V b Aux) g.d)
    (a c : PortRef A M V D b Aux g.d) (r : Nat) (z₀ : Mandate p M V) : Prop where
  life : block (F.changed w) r≤block (F.changed w) c.output+capacity p
  stop : z₀.mode=Pay.Mode.terminalV →
    block (F.changed w) r≤block (F.changed w) a.output+E.times.terminal
  before : z₀.mode≠Pay.Mode.terminalV → c.output<r
  wait : z₀.mode≠Pay.Mode.terminalV →
    block (F.changed w) a.output+(E.times.near+E.times.delay)≤block (F.changed w) r
  pilot : z₀.mode≠Pay.Mode.terminalV → E.pilot.Qualified E.radius w a.output

namespace Approved
variable (h : Approved J E S t a c i j k o d)
  (tm : OnTime E (S.script t) a c (S.position t j) d.plan)
include h tm

theorem before : S.portAt t c < j := by
  by_cases e : d.plan.mode=Pay.Mode.terminalV
  · rw [(h.reach.term (h.plan ▸ e)).1]
    exact h.toPortIssue.finish.2.2
  exact local_lt (h.reach.ord (h.plan ▸ e)).1 (tm.before e) h.toPortIssue.arm_order

theorem waited :
    Shots.ready F S.past (E.times.near+E.times.delay) t (i+1) j d := by
  by_cases u : d.plan.mode=Pay.Mode.terminalV
  · exact .inl u
  have e := tm.wait u
  rw [←h.launch] at e
  exact .inr (.inr e)

theorem timely (typed : Archive.Typed E) : (S.poll J E t).Timely (i+1) := by
  apply (Booklet.precise _ _ _ _).mpr
  rw [h.request typed,h.toPortIssue.boundary,h.toPortIssue.kind]
  refine ⟨h.before tm,h.reach.within.2,(by intro e;cases e),?_⟩
  change decide (d.plan.mode=Pay.Mode.terminalV)=true →
    (S.sample J E t).clock (t.length+1) ≤ (S.sample J E t).clock (i+1)+E.times.terminal
  intro e
  have e' := of_decide_eq_true e
  rw [←(h.reach.term (h.plan ▸ e')).1,Archive.time h.toPortIssue.valid,h.toPortIssue.at_clock]
  exact tm.stop e'

theorem qualified (typed : Archive.Typed E) :
    (S.poll J E t).Qualified (i+1) := by
  refine ⟨h.timely tm typed,fun _ e => ?_⟩
  change ((S.sample J E t).request (i+1)).terminal=false at e
  rw [h.request typed] at e
  change decide (d.plan.mode=Pay.Mode.terminalV)=false at e
  change ((S.sample J E t).notice (i+1)).weak
  rw [h.toPortIssue.notice]
  exact tm.pilot (of_decide_eq_false e)

theorem lasting (y : l+1≤j) : ¬(S.sample J E t).expires (i+1) (l+1) := by
  rw [Booklet.expires,h.toPortIssue.close_clock,h.toPortIssue.notice,Archive.time h.toPortIssue.valid]
  exact Nat.not_lt_of_le (Nat.le_trans ((F.changed _).label_mono
    (point_order _ _ (Nat.le_of_succ_le y))) tm.life)
end Approved

end Dossier
end
end GSH.Mixed.Cold

