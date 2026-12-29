module

public import GSH.PortLists.ArchiveWitness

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


structure Earlier (A₀ : Solicits p) (E : Ledger F)
    (w : Journal A M (Record D M V b Aux) g.d) (h : Replacement p) (r i : Nat)
    (δ : Int) : Prop where
  saved : ∀ v, Archive.deposited h r v → A₀.Old U δ v
  rows : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    r≤z.output → z.output<i →
    block (F.changed w) i≤block (F.changed w) z.output+capacity p → A₀.Old U δ z.row
  visits : ∀ j, r≤j → F.Prior (capacity p) w i j →
    block (F.changed w) j+E.times.near<block (F.changed w) i →
    A₀.Old U δ (E.voice.row (erase w) j)

namespace Earlier
variable (pre : Earlier A₀ E w h r a.output δ)
include pre

theorem checked (typed : Archive.Typed E)
    (ok : Almanac.permitted L w) (own : a.Own c L (erase w))
    (lose : ∀ v, A₀.Old U δ v → ¬Beacon.Signed U v a.column) :
    Archive.allows E h w r a.output (E.announce w a.output) := by
  rw [(E.low_at ok own).1]
  have normalized (v : Beacon.Past p) (old : A₀.Old U δ v) :
      ¬Beacon.Signed U v a.norm.column :=
    mt (same_signed (show RowsAt U 0 v v from rfl) a.norm_ok.column).mpr (lose _ old)
  constructor
  · intro e f u life _
    have here := pre.saved (Archive.entrance r f) ⟨e,f,u,by omega,rfl⟩
    exact mt (Archive.signifies r f a.norm.column).mpr (normalized _ here)
  intro j low high v looked bound need
  rcases looked with ⟨on,rfl⟩|⟨z,z₀,rfl,rfl⟩
  · have far := need.resolve_left (fun e => typed _ _ (e.mpr (by trivial)))
    exact normalized _ (pre.visits _ low ⟨high,on,bound⟩ far)
  exact mt (z.norm_ok.signs a.norm_ok).mpr (lose _ (pre.rows _ z₀ low high bound))

theorem opening (typed : Archive.Typed E)
    (ok : Almanac.permitted L w) (own : a.Own c L (erase w)) (left : a.kind.left)
    (want : A₀.Wants (a.left-δ) a.saved.left) :
    Archive.allows E h w r a.output (E.announce w a.output) :=
  pre.checked typed ok own (fun _ old => Solicits.low_left left want old)

theorem singleV (typed : Archive.Typed E)
    (ok : Almanac.permitted L w) (own : a.Own a L (erase w))
    (ex : Almanac.ExposedV W a cut y₀ q₀ r₀ brief)
    (wide : Almanac.Sufficient W F) (west : A₀.left U (cut-δ)) :
    Archive.allows E h w r a.output (E.announce w a.output) :=
  pre.checked typed ok own (fun _ old => Solicits.OnLeft.loses cut ex wide west old)

end Earlier

end
end GSH.Mixed.Cold

