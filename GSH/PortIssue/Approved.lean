module

public import GSH.PortIssue.Pending
public import GSH.Mixed.Prospective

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


namespace PortIssue
variable (h : PortIssue J E S t a c i)
include h

theorem arm_order : S.first≤c.output := Nat.le_trans h.ordered h.opening.order

theorem finish :
    FirstGap t (S.portAt t c) ∧ S.position t (S.portAt t c)=c.output ∧ S.portAt t c<t.length :=
  h.at_stage.port h.opening.end_known h.arm_order

theorem kind : (S.sample J E t).kind (i+1)=.slot := by
  rw [Booklet.kind,ite_eq_right (Nat.succ_ne_zero _),h.notice,ite_eq_left (by exact True.intro)]

theorem present : ((S.sample J E t).notice (i+1)).present := by rw [h.notice];trivial

theorem boundary : ((S.sample J E t).notice (i+1)).last=S.portAt t c+1 := by
  rw [h.notice];rfl

theorem at_clock : (S.sample J E t).clock (i+1)=block (F.changed (S.script t)) a.output := by
  rw [Archive.time h.valid,h.launch]

theorem close_clock :
    (S.sample J E t).clock ((S.sample J E t).notice (i+1)).last=
      block (F.changed (S.script t)) c.output := by
  rw [h.boundary,Archive.time h.valid,h.finish.2.1]
end PortIssue

structure Approved (J : Dispatching F) (E : Ledger F)
    (S : RegisterState A M V D b Aux g.d)
    (t : Incidence.Program A M V D b Aux g.d)
    (a c : PortRef A M V D b Aux g.d) (i j k : Nat)
    (o : Ticket p M V) (d : Bid p M V) : Prop extends PortIssue J E S t a c i where
  past : Archive.allows E S.start.past (S.script t) S.first a.output
    (E.announce (S.script t) a.output)
  low : J.low (S.script t) a.output (S.position t k)=some o
  stage : a.output≤S.position t k
  reach : F.Travel S.past t k j o
  value : Almanac.payoff (T:=T) t k j o=d

namespace Approved
variable (h : Approved J E S t a c i j k o d)
include h

theorem order : i≤k := by
  rw [h.index,portAt]
  have eq := local_order S.past t h.stage
  unfold position at eq
  rwa [local_point _ h.reach.2.2.1] at eq

theorem eligible (typed : Archive.Typed E) : S.Eligible J E t i j d := by
  refine Dossier.eligible.mpr ⟨h.mark,?_,k,o,h.order,?_,h.reach,h.value⟩
  · rw [Archive.prior typed h.toPortIssue.valid h.mark,h.launch]
    exact h.past
  rw [h.launch,J.low_visit h.opening.start.1];exact h.low

theorem request (typed : Archive.Typed E) :
    (S.sample J E t).request (i+1) =
      Shots.report F S.past (F.writer S.past (Capsule.still _))
        (E.times.near+E.times.delay) t (i+1) j d :=
  Dispatching.charge (h.eligible typed).1

theorem plan : d.plan=o.plan := by rw [←h.value];rfl
end Approved

end Dossier
end
end GSH.Mixed.Cold

