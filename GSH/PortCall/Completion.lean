module

public import GSH.PortCall.Delivery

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
include e

theorem terminalV
    (bt : Balance J S t a i v₀) (right : c.Writes)
    (goal : c.saved.right.packet.plan.target=none)
    (finish : Through t)
    (distance : let P := F.line (erase (S.script t))
                P.pick c.output<P.bound → P.Fewer (P.pick c.output) p.L.d P.bound)
    (room : p.L.d+23≤E.times.terminal) :
    Booked J E S t a c i (vstart F (S.script t) c) (headAt (S.script t)) (taskV c)
      v₀ c.saved.right.packet.y := by
  let P := F.line (erase (S.script t))
  let Q := F.changed (S.script t)
  let start := vstart F (S.script t) c
  have first : headAt S.past≤start :=
    Nat.le_trans e.arm_order (le_portPost _ _)
  have target : c.saved.right.packet.plan.goal=.terminal := by
    rw [LowPlan.goal,goal]
  have final : (taskV c).mode=Pay.Mode.terminalV := by rw [taskV,target];rfl
  have can : c.saved.right.packet.plan.fresh J.minV := by intro x h;rw [goal] at h;contradiction
  have fewer : Alive P start → P.Fewer start p.L.d P.bound := by
    intro h
    unfold start vstart portPost at h ⊢
    split
    · next on => exact distance on
    · next off =>
      exfalso
      split at h
      · next y => exact off y
      exact e.opening.end_known.void (F:=F) e.valid (Nat.sub_le _ _) (Nat.le_refl _) h.2
  have extent : block Q (headAt (S.script t))≤block Q c.output+p.L.d+1 := by
    by_cases live : P.pick c.output<P.bound
    · have on := e.post_visit right live
      have cap : Q.Fewer start p.L.d P.bound := (current_fewer first).mpr (fewer on.alive)
      have life := carried (q:=headAt (S.script t)) on cap
      have b : block Q start≤block Q c.output+1 := pick_count Q _
      change block Q _≤block Q start+_ at life
      omega
    exact Nat.le_trans (past_end (P:=Q) live) (by omega)
  refine e.bookV bt right can (.inr ⟨rfl,finish,target,?_⟩) ⟨?_,?_,fun bad => (bad final).elim⟩
  · intro h
    rw [Aim.left_some (show (taskV c).aim.cap=some p.L.d from rfl)]
    exact fewer h
  · have := capacity_large p
    change block Q _≤block Q _+_
    omega
  · intro _
    have span := e.opening.span F e.valid (Cold.Pending.clear S.past t) e.ordered
    change block Q c.output ≤ block Q a.output + 22 at span
    change block Q _≤block Q _+_
    omega

end PortIssue

end Dossier
end
end GSH.Mixed.Cold

