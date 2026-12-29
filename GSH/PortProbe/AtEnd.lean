module

public import GSH.PortProbe.Pre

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


namespace PortProbe
open GSH.Beacon
variable {ω : Incidence.Opening D V}
open PortPack

theorem cleared (k : a.Known L (erase w)) (ok : Almanac.permitted L w) :
    block (F.changed w) a.output=block (F.changed w) (a.haltAt s) := by
  apply Nat.le_antisymm _ (PortPack.mono F w (k.halt F.space).2)
  apply Classical.byContradiction
  intro e
  have d := Nat.lt_of_not_ge e
  obtain ⟨late,on⟩ := blocks_later d
  have prev := Almanac.prior_halt (F:=F) ok k on.alive.2 late
  exact Nat.lt_asymm (nextBlock d) prev

theorem lifted (k : a.Known L (erase w)) (ok : Almanac.permitted L w)
    (early : F.Prior j w a.output i) : F.Prior j w (a.haltAt s) i :=
  ⟨Almanac.prior_halt (F:=F) ok k early.2.1.alive.2 (Nat.le_of_lt early.1),
    early.2.1,by rw [← cleared k ok]; exact early.2.2⟩

theorem Permit.applies (e : Permit E l w r (a.haltAt s) h ω) (known : a.Known L (erase w)) :
    Standing E l w r a.output h ω a.left := by
  unfold Permit at e
  rw [a.halt_eq F.space,Int.add_sub_cancel] at e
  refine ⟨e.ok,e.kept,?_,fun _ p₀ => e.live _ (lifted known e.ok p₀),?_⟩
  · intro z k lt age
    rw [cleared known e.ok] at age
    apply e.low _ k _ age
    have := k.apart known lt
    have := F.space.facts
    unfold PortRef.haltAt
    omega
  intro j le p₀ far
  rw [cleared known e.ok] at far
  exact e.settled _ le (lifted known e.ok p₀) far

theorem Permit.requests (e : Permit E l w r (a.haltAt s) h a.saved.left)
    (known : a.Known L (erase w)) :
    ∃ A₀ : Solicits p, Earlier A₀ E w h r a.output 0 ∧
      A₀.Before F 0 l E.radius w a ∧ A₀.Wants (a.left-0) a.saved.left :=
  ⟨_,(e.applies known).pre,(e.applies known).checks,by rw [Int.sub_zero]; exact wants ..⟩


end PortProbe
end
end GSH.Mixed.Cold

