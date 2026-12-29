module

public import GSH.PortPack.Covers

@[expose] public section

/-! Geometric interface. Earlier arms use the same literal history.
Later arms may be read in coordinates of a different earlier history. -/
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

structure Prior (E : Ledger F)
    (w : Journal A M (Record D M V b Aux) g.d)
    (t : Incidence.Program A M V D b Aux g.d)
    (r i k m : Nat) : Prop where
  ok : Almanac.permitted L w
  low : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    z.output<i → close F w m i (z.atSlot s) → PortPack.low F t m k z
  live : ∀ j, j<i → Attend (F.changed w) j → close F w m i j → raw F t m k j
  settled : ∀ j, j<i → Attend (F.changed w) j → close F w m i j →
    r≤j → block (F.changed w) j+E.times.near<block (F.changed w) i →
    E.voice.row t j=E.voice.row (erase w) j

structure Later (E : Ledger F)
    (w : Journal A M (Record D M V b Aux) g.d)
    (t : Incidence.Program A M V D b Aux g.d)
    (i k m : Nat) (Δ : Int) : Prop where
  ok : Almanac.permitted L w
  low : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    i<z.output → close F w m i (z.atSlot s) →
    ∃ z', PortPack.low F t m k z' ∧ PortRef.Same Δ z' z
  live : ∀ j, i+s.δ+250*s.R<j → Alive (F.changed w) j → close F w m i j →
    ∃ u, raw F t m k u ∧ (u:Int)+Δ=j
  settled : ∀ j, i<j → Attend (F.changed w) j → close F w m i j →
    block (F.changed w) i+E.times.near<block (F.changed w) j →
    ∃ u, raw F t m k u ∧ ColumnsAt U Δ (E.voice.column t u) (E.voice.column (erase w) j)

theorem Prior.use (d : Prior E w t r i k m) (h : Replacement p) (δ : Int) :
    West (array E t m k h r δ) E w h r i m δ where
  ok := d.ok
  kept v a := ⟨_,.inr ⟨_,a,rfl⟩,row ..⟩
  low z h' lt u := by
    have g := d.low z h' lt u
    exact ⟨⟨_,⟨_,g,rfl⟩,(Solicits.fix U δ z.right).past _ _⟩,
      _,.inl (.inl ⟨_,g,rfl⟩),row ..⟩
  live j lt a u := ⟨_,d.live j lt a u,rfl⟩
  settled j lt a u v y := by
    rw [←d.settled j lt a u v y]
    exact ⟨_,.inl (.inr ⟨_,d.live j lt a u,rfl⟩),row ..⟩

end PortPack

end
end GSH.Mixed.Cold

