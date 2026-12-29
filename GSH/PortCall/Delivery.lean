module

public import GSH.PortCall.Span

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

theorem orderedV {name : VName p}
    (bt : Balance J S t a i v₀) (right : c.Writes)
    (goal : c.saved.right.packet.plan.target=some name)
    (available : (F.line (erase (S.script t))).pick c.output<(F.changed (S.script t)).bound)
    (price : name.applies (F.line (erase (S.script t))) s.δ (vstart F (S.script t) c) q m)
    (fresh : J.minV≤m) (enough : E.times.near+E.times.delay≤m) :
    Booked J E S t a c i (vstart F (S.script t) c) q (taskV c) v₀ c.saved.right.packet.y := by
  let start := vstart F (S.script t) c
  let P := F.line (erase (S.script t))
  let Q := F.changed (S.script t)
  have low : a.output≤start := Nat.le_trans e.opening.order (le_portPost _ _)
  have can : c.saved.right.packet.plan.fresh J.minV := by
    intro x h
    have := Option.some.inj (goal.symm.trans h)
    subst x;exact Nat.le_trans fresh price.1
  have on : Attend Q start := e.post_visit right available
  have limit : headAt S.past≤start := Nat.le_trans e.ordered low
  have ht : name.goal.points Q s.δ start False q :=
    (current_goal limit _).mpr price.2.1
  have cap : Q.Fewer start p.L.d q := (current_fewer limit).mpr price.2.2
  have hh : q<Q.bound ∧ block Q start+name.count.val≤block Q q := by
    apply walks name.count name.rank on (r:=s.δ)
    unfold VName.goal at ht
    cases e' : name.rank <;> rw [e'] at ht <;> exact ht
  have late : start<q := by
    have := price.1
    have := E.times.lag
    apply Nat.lt_of_not_ge
    intro ne;have := Q.label_mono (f:=Q.pick 0) ne
    unfold block at hh
    omega
  have named : c.saved.right.packet.plan.goal=name.goal := by
    rw [LowPlan.goal,goal]
  have m₀ : (taskV c).aim.target=name.goal := named
  have ord : (taskV c).mode≠Pay.Mode.terminalV := by
    intro term
    have ends : (taskV c).aim.Ends := (Mandate.terminal (by trivial : (taskV c).valid)).mp term
    unfold Aim.Ends at ends
    rw [m₀] at ends;rw [ends] at ht;exact ht.2
  refine e.bookV bt right can (.inl ⟨on,late,on.alive,?_,?_⟩) ⟨?_,fun term => (ord term).elim,?_⟩
  · rw [m₀];exact price.2.1
  · rw [Aim.left_some (show (taskV c).aim.cap=some p.L.d from rfl)]
    exact price.2.2
  · have life := limit_low on hh.1 cap
    have gap : block Q start≤block Q c.output+1 := pick_count Q _
    have := capacity_large p
    change block Q _≤block Q _+_
    omega
  · intro _
    exact Nat.le_trans (Nat.add_le_add (Q.label_mono low)
      (Nat.le_trans enough price.1)) hh.2

end PortIssue


end Dossier
end
end GSH.Mixed.Cold

