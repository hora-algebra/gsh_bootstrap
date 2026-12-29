module

public import GSH.PortCall.Booked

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

variable {v₀ v₁ v₂ : V}
  {X : RegisterState A M V D b Aux g.d}
  {m₀ : Mandate p M V}
  {base : Journal A M (Record D M V b Aux) g.d}


def vstart (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (c : PortRef A M V D b Aux g.d) :=
  portPost (F.line (erase w)) c.output

def taskV (c : PortRef A M V D b Aux g.d) : Mandate p M V :=
  .low c.saved.right.packet.plan 0 c.saved.right.packet.plan.goal

namespace PortIssue
variable (e : PortIssue J E S t a c i)
include e

theorem post_room : vstart F (S.script t) c≤headAt (S.script t) := by
  rw [←erase_head,vstart,portPost]
  split
  · next yes => exact F.inside e.valid yes
  exact e.opening.end_known.long.2.1

theorem asksV (right : c.Writes) (yes : c.saved.right.packet.plan.fresh J.minV) :
    J.low (S.script t) a.output (vstart F (S.script t) c)=
      some (expected J (S.script t) a (vstart F (S.script t) c) (taskV c)
        c.saved.right.packet.y) := by
  rw [J.low_own e.opening,ite_eq_right (by rw [right.2];decide),ite_eq_left right.1,
    Almanac.askV,billV,ite_eq_left ⟨(Almanac.v_spec e.opening).mpr ⟨e.valid,rfl⟩,yes⟩]
  rfl

theorem bookV (bt : Balance J S t a i v₀)
    (right : c.Writes) (yes : c.saved.right.packet.plan.fresh J.minV)
    (go : Departure F (S.script t) t (taskV c) (vstart F (S.script t) c) q)
    (appt : Appointment E (S.script t) a c q (taskV c)) :
    Booked J E S t a c i (vstart F (S.script t) c) q (taskV c) v₀ c.saved.right.packet.y :=
  ⟨e,bt,e.asksV right yes,Nat.le_trans e.opening.order (le_portPost _ _),e.post_room,
    trivial,go,appt⟩

theorem post_visit (right : c.Writes)
    (on : (F.line (erase (S.script t))).pick c.output<(F.changed (S.script t)).bound) :
    Attend (F.changed (S.script t)) (vstart F (S.script t) c) := by
  let P := F.line (erase (S.script t))
  have bound : P.pick c.output<P.bound := on
  have marker := ((search _ _ c.output).yes bound)
  have post : (F.changed (S.script t)).post (P.pick c.output) :=
    (Journal.post P _).mpr (.inl ((e.opening.end_known.post e.valid bound).2.2 right))
  rw [vstart,portPost,ite_eq_left bound]
  apply Orbit.post ⟨on,marker⟩ post
  exact (search _ _ _).least _ (Nat.zero_le _) bound marker

end PortIssue


end Dossier
end
end GSH.Mixed.Cold

