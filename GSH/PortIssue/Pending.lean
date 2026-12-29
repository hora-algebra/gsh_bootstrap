module

public import GSH.PortIssue.Local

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


theorem Waiting.issued (e : Waiting J E u y S x) (own : a.Own c L (u++y))
    (lo : a.haltAt s≤headAt u) (hi : headAt u≤a.output) :
    PortIssue J E S (x++y) a c (S.portAt (x++y) a) := by
  rw [←e.script] at own
  have early : S.first≤a.output := by
    rw [←e.head] at hi
    exact Nat.le_trans (bounds _ _ _).1 hi
  obtain ⟨at_gap,launch,strict⟩ := e.arrived.port own.start.1 early
  refine ⟨e.arrived,own,at_gap,launch,?_⟩
  intro i j d won bad
  have bound : x.length≤j := Nat.le_of_not_gt fun h => e.quiet won (by omega)
  have regular : d.plan.mode≠Pay.Mode.terminalV := by
    intro term
    have e := (won.end_eq term).1
    omega
  have bottom : a.haltAt s≤S.position (x++y) j := by
    rw [←e.head] at lo
    exact Nat.le_trans lo (point_order _ _ bound)
  have upper : S.position (x++y) j≤a.output := by
    rw [←launch]
    exact point_order _ _ (Nat.le_of_lt_succ bad)
  exact empty_interval (F:=F) own.start.1 e.arrived.valid bottom upper (won.ordinary regular).2.2.2

namespace PortIssue
variable (h : PortIssue J E S t a c i)
include h

theorem valid : Almanac.permitted L (S.script t) := h.at_stage.valid

theorem ordered : S.first≤a.output := by
  rw [←h.launch];exact (bounds _ _ _).1

theorem index : i=S.portAt t a := by
  rw [portAt,←h.launch]
  exact (local_point _ h.mark).symm

theorem strict : i<t.length := by
  rw [h.index];exact (h.at_stage.port h.opening.start.1 h.ordered).2.2

theorem notice :
    (S.sample J E t).notice (i+1)=
      (Message.low (E.pilot.Qualified E.radius (S.script t) a.output)
        a.norm c.norm).notice (localAt S.past t c.output+1) := by
  obtain ⟨q,r⟩ := E.low_at h.valid h.opening
  change (E.signal S.past t i).notice (E.untilAt S.past t i+1)=_
  rw [Ledger.signal,Ledger.untilAt,ite_eq_left h.mark,ite_eq_left h.mark]
  have eq : point S.past t i=a.output := h.launch
  unfold script at q r
  rw [eq,q,r]
  rfl

theorem pending : S.Pending J E t (i+1) := by
  apply h.quiet.no_visit
  change (S.sample J E t).kind (i+1)≠_
  rw [Booklet.kind,ite_eq_right (Nat.succ_ne_zero _),h.notice,ite_eq_left (by exact True.intro)]
  exact fun h => by cases h

end PortIssue
end Dossier
end
end GSH.Mixed.Cold

