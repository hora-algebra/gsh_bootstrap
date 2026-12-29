module

public import GSH.PortWest.Edge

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


namespace PortPack

open GSH.Beacon
variable {w' : Journal A M (Record D M V b Aux) g.d}

namespace Approach
variable (e : Approach F w t r i k)
include e

theorem next (att : Attend (F.changed w) j) (fresh : r≤j)
    (before : block (F.changed w) j<block (F.changed w) i) :
    (F.line (erase w)).next j≤k ∧ Alive (F.line (erase w)) ((F.line (erase w)).next j) := by
  obtain ⟨start,n,eq⟩ := att
  unfold block at before
  rw [(F.changed w).visit eq start] at before
  have later := blocks_later (P:=F.changed w) (j:=i) before
  rw [Chart.step_succ,eq] at later
  have visit : (F.changed w).next j=(F.line (erase w)).next j :=
    (e.pending.after _).successor fresh
  rw [←visit]
  exact ⟨e.early _ later.1 later.2,later.2.alive⟩

theorem upstream (marked : Causal E) (m : Nat) : Prior E w t r i k m where
  ok := e.ok
  low _ := e.past
  live _ := e.live
  settled j _ att _ prior far := by
    obtain ⟨le,on⟩ := e.next att prior (by omega)
    exact marked e.ok e.donor (e.same.shorter le) on att.alive (Nat.le_refl _)

end Approach

theorem first (fin : F.Final) (ok : Almanac.permitted L w) (donor : WellFormed L t)
    (pending : Cold.Pending w r) (same : Smooth R.letter (erase w) t (a.haltAt s))
    (known : a.Known L (erase w)) :
    Approach F w t r a.output (a.haltAt s) := by
  refine ⟨fin,ok,donor,pending,same,(known.halt F.space).2,?_,?_⟩
  · intro z k order
    have := k.apart known order
    have := F.space.facts
    unfold PortRef.haltAt
    omega
  intro j early attend
  exact Nat.le_of_lt (Almanac.prior_halt (F:=F) ok known attend.alive.2 early)

theorem visit (u : SmoothSite F r w w' k)
    (fin : F.Final) (known : a.Known L (erase w)) 
    (late : k<a.output)
    (none : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
      z.output<a.output → z.output<k)
    (gap : ∀ j, k<j → j<a.output → ¬Attend (F.changed w) j) :
    Approach F w (erase w') r a.output k := by
  refine ⟨fin,u.first,u.second,u.pending,u.same,Nat.le_of_lt late,none,?_⟩
  intro j lt now
  refine Nat.le_of_not_gt fun positive => gap j positive ?_ now
  have := known.distinct u.first now
  have := known.large F.space
  have := F.space.facts
  omega

end PortPack

end
end GSH.Mixed.Cold

