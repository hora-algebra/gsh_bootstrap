module

public import GSH.PortPack.Arrays

@[expose] public section

/-! From the exact chronological horizons to the raw charged windows. -/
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
def radius (m : Nat) := 100*(m+2)
def close (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (m i j : Nat) :=
  distance (pay F w i) (pay F w j) (radius m*s.δ)

def neighbors (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (m i j : Nat) :=
  block (F.changed w) i≤block (F.changed w) j+m ∧
    block (F.changed w) j≤block (F.changed w) i+m

theorem cost (ok : Almanac.permitted L w) (near : neighbors F w m i j) :
    close F w m i j := by
  have := pay_near ok near.1
  have := pay_near ok near.2
  unfold close distance radius
  rw [Nat.mul_assoc,Nat.add_mul]
  omega

theorem low_cost (ok : Almanac.permitted L w)
    (known : a.Known L (erase w)) (near : neighbors F w m i a.output) :
    close F w m i (a.atSlot s) := by
  refine cost ok ?_
  rw [neighbors,known.label F ok]
  exact near

theorem mono (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (le : i≤j) :
    block (F.changed w) i≤block (F.changed w) j := (F.changed w).label_mono le

theorem before (prior : F.Prior k w i j) (span : k≤m) :
    neighbors F w m i j := by
  obtain ⟨lt,_,age⟩ := prior
  have := mono F w (Nat.le_of_lt lt)
  unfold neighbors
  omega

theorem after (later : F.Later k w i j) (span : k≤m) :
    neighbors F w m i j := by
  obtain ⟨lt,_,age⟩ := later
  have := mono F w (Nat.le_of_lt lt)
  unfold neighbors
  omega

theorem ambient (ok : Almanac.permitted L w) (near : F.Ambient k w i j)
    (span : k≤m) : close F w m i j := by
  obtain ⟨a,future,_,lo,hi⟩ := near
  have fromA := pay_near ok (after future span).2
  have le : pay F w i≤pay F w j := (F.line _).ordered _ (by have := future.1;omega)
  have hi₁ := (F.line (erase w)).ordered s.δ hi
  have hi₂ : (F.changed w).clock s.δ ((F.changed w).next a)≤
      (F.changed w).clock s.δ a+100*s.δ := (speed (F.measured _ ok) w).step a
  rw [pay_eq,pay_eq] at hi₂
  change pay F w j≤pay F w ((F.changed w).next a) at hi₁
  unfold close distance radius
  rw [Nat.mul_assoc,Nat.add_mul]
  omega

theorem stretch (m d : Nat) : radius m*d+9000*d≤scope m*d := by
  rw [←Nat.add_mul]
  exact Nat.mul_le_mul_right d (by unfold radius scope;omega)

end PortPack

end
end GSH.Mixed.Cold

