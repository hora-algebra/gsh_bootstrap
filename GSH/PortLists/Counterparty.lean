module

public import GSH.PortLists.Arrival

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

structure Scheduled (J : Dispatching F) (E : Ledger F)
    (S : RegisterState A M V D b Aux g.d) (t : Incidence.Program A M V D b Aux g.d)
    (a c : PortRef A M V D b Aux g.d) (i j k : Nat)
    (o : Ticket p M V) (d : Bid p M V) : Prop extends PortIssue J E S t a c i where
  low : J.low (S.script t) a.output (S.position t k)=some o
  stage : a.output≤S.position t k
  reach : F.Travel S.past t k j o
  value : Almanac.payoff (T:=T) t k j o=d
  appointment : Appointment E (S.script t) a c (S.position t j) d.plan

namespace Scheduled
variable (e : Scheduled J E S t a c i j k o d)
include e

theorem checked
    (past : Archive.allows E S.start.past (S.script t) S.first a.output
      (E.announce (S.script t) a.output)) :
    Approved J E S t a c i j k o d :=
  ⟨e.toPortIssue,past,e.low,e.stage,e.reach,e.value⟩

variable (typed : Archive.Typed E)
    (pre : Earlier A₀ E (S.script t) S.start.past S.first a.output δ)
    (post : Subsequent A₁ E (S.script t) c.output (S.position t j) d.plan δ')
    (calibrated : E.pilot=F.pilots (B:=B) Z r)
    (left : a.kind.left) (right : c.kind.right)
    (want : A₀.Wants (a.left-δ) a.saved.left)
    (give : A₁.Gives (c.right-δ') c.saved.right)
include typed pre

theorem sender (left : a.kind.left)
    (want : A₀.Wants (a.left-δ) a.saved.left) :
    Approved J E S t a c i j k o d :=
  e.checked (pre.opening typed e.toPortIssue.valid e.opening left want)

include post calibrated right give left want in
theorem pair
    (before : d.plan.mode≠Pay.Mode.terminalV →
      A₀.Before F δ r E.radius (S.script t) a)
    (after : d.plan.mode≠Pay.Mode.terminalV →
      A₁.After F δ' r E.radius (S.script t) c) :
    S.Due J E t (i+1) j d := by
  have mine := e.sender typed pre left want
  apply mine.reaches e.appointment typed post right give
  intro u
  rw [calibrated]
  exact (mine.allowed e.appointment u).paired Z left right (before u) (after u) want give

end Scheduled

end Dossier

end
end GSH.Mixed.Cold

