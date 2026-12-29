module

public import GSH.PortPack.Span

@[expose] public section

/-! What a donor must know on the two sides. Weak auxiliary checks do
not require a choice of visit, or a decision on a nearby high row. -/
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
def budget (p : Param) (e l : Nat) := capacity p+e+l

structure West (A₀ : Solicits p) (E : Ledger F)
    (w : Journal A M (Record D M V b Aux) g.d)
    (h : Replacement p) (r i m : Nat) (δ : Int) : Prop where
  ok : Almanac.permitted L w
  kept : ∀ v, Archive.deposited h r v → A₀.Old U δ v
  low : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    z.output<i → close F w m i (z.atSlot s) →
    (∃ v, A₀.W v ∧ WAt U δ v z.back) ∧ A₀.Old U δ z.row
  live : ∀ j, j<i → Attend (F.changed w) j → close F w m i j → A₀.prior (j-δ)
  settled : ∀ j, j<i → Attend (F.changed w) j → close F w m i j →
    r≤j → block (F.changed w) j+E.times.near<block (F.changed w) i →
    A₀.Old U δ (E.voice.row (erase w) j)

structure East (A₁ : Solicits p) (E : Ledger F)
    (w : Journal A M (Record D M V b Aux) g.d)
    (i m : Nat) (δ : Int) : Prop where
  ok : Almanac.permitted L w
  low : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    i<z.output → close F w m i (z.atSlot s) →
    (∃ v, A₁.Z v ∧ EAt U δ v z.ahead) ∧ A₁.New U δ z.column
  live : ∀ j, i+s.δ+250*s.R<j → Alive (F.changed w) j → close F w m i j →
    A₁.later (j-δ)
  settled : ∀ j, i<j → Attend (F.changed w) j → close F w m i j →
    block (F.changed w) i+E.times.near<block (F.changed w) j →
    A₁.New U δ (E.voice.column (erase w) j)

end PortPack

end
end GSH.Mixed.Cold

