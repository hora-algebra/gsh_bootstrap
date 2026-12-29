module

public import GSH.PortStop.Closing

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


namespace PortIssue
variable (e : PortIssue J E S t a c i)
  (hard : c.kind.hard)
include e hard

theorem closes :
    c.output=headAt (S.script t) ∧ S.portAt t c+1=t.length ∧ Through t := by
  have one : One (erase (S.script t)) := by rw [write_erase];exact e.at_stage.segment.2
  obtain ⟨endAt,steps,last⟩ := hard_shape F.length_pos e.opening.end_known one hard
  rw [erase_head] at endAt
  rw [e.at_stage.local e.arm_order,write_erase,List.length_append] at steps
  rw [write_erase,seals_append,e.at_stage.clear,Nat.zero_add] at last
  refine ⟨endAt,?_,?_⟩
  · unfold portAt;omega
  have lit := Tape.through (Nat.pos_of_ne_zero last)
  rw [alone.mp e.at_stage.one] at lit
  exact lit

theorem held : J.low (S.script t) a.output r=none := by
  rw [J.low_own e.opening,ite_eq_left hard]

theorem cutoff (enough : 22≤E.times.terminal) :
    (S.poll J E t).block (S.poll J E t).stop≤
      (S.poll J E t).start (i+1)+(S.poll J E t).T := by
  have endAt := (e.closes hard).1
  have clock := e.opening.span F e.valid (Cold.Pending.clear S.past t) e.ordered
  unfold poll
  rw [Booklet.start,e.at_clock]
  change ((S.sample J E t).episode E.times U).block (applyAt (S.sample J E t).size)≤
    block _ _+E.times.terminal
  rw [Booklet.application_block]
  change (S.sample J E t).clock (t.length+1)≤_
  have finish : S.position t t.length=headAt (S.script t) := by
    rw [script,length_at,position,stop]
  rw [Archive.time e.valid,finish,←endAt]
  exact Nat.le_trans clock (Nat.add_le_add_left enough _)

end PortIssue


end Dossier
end
end GSH.Mixed.Cold

