module

public import GSH.PortLists.Clearance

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


namespace Dossier

structure Appointment (E : Ledger F) (w : Journal A M (Record D M V b Aux) g.d)
    (a c : PortRef A M V D b Aux g.d) (r : Nat) (m₀ : Mandate p M V) : Prop where
  life : block (F.changed w) r≤block (F.changed w) c.output+capacity p
  stop : m₀.mode=Pay.Mode.terminalV →
    block (F.changed w) r≤block (F.changed w) a.output+E.times.terminal
  wait : m₀.mode≠Pay.Mode.terminalV →
    block (F.changed w) a.output+(E.times.near+E.times.delay)≤block (F.changed w) r

namespace Approved
variable (e : Approved J E S t a c i j k o d)
    (appt : Appointment E (S.script t) a c (S.position t j) d.plan)
include e

theorem short :
    block (F.changed (S.script t)) c.output≤block (F.changed (S.script t)) a.output + 22 :=
  e.opening.span F e.toPortIssue.valid (Cold.Pending.clear S.past t) e.toPortIssue.ordered

include appt

theorem spacious (ord : d.plan.mode≠Pay.Mode.terminalV) :
    block (F.changed (S.script t)) c.output+2*E.radius<
      block (F.changed (S.script t)) (S.position t j) := by
  have := appt.wait ord
  have := e.short
  have := E.first
  omega

theorem allowed (ord : d.plan.mode≠Pay.Mode.terminalV) :
    Solicits.Eligible F E.radius (S.script t) a c :=
  ⟨e.opening,e.toPortIssue.valid,Nat.le_trans
    (Nat.le_of_lt (e.spacious appt ord)) ((F.changed _).label_mono (bounds _ _ j).2)⟩

theorem onTime (pilot : d.plan.mode≠Pay.Mode.terminalV →
    E.pilot.Qualified E.radius (S.script t) a.output) :
    OnTime E (S.script t) a c (S.position t j) d.plan := by
  refine ⟨appt.life,appt.stop,?_,appt.wait,pilot⟩
  intro u
  apply Nat.lt_of_not_ge
  intro l
  have z : block (F.changed (S.script t)) (S.position t j)≤
      block (F.changed (S.script t)) c.output := (F.changed _).label_mono l
  have := e.spacious appt u
  omega

theorem reaches (typed : Archive.Typed E) (later : Subsequent A₁ E (S.script t)
      c.output (S.position t j) d.plan δ')
    (right : c.kind.right) (give : A₁.Gives (c.right-δ') c.saved.right)
    (pilot : d.plan.mode≠Pay.Mode.terminalV →
      E.pilot.Qualified E.radius (S.script t) a.output) :
    S.Due J E t (i+1) j d :=
  e.due typed (e.onTime appt pilot) (later.closing right give) (e.ready right)

end Approved
end Dossier

end
end GSH.Mixed.Cold

