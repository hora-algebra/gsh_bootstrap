module

public import GSH.PortWest.Prompt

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


structure Approach (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d)
    (t : Incidence.Program A M V D b Aux g.d) (r i k : Nat) : Prop where
  fin : F.Final
  ok : Almanac.permitted L w
  donor : WellFormed L t
  pending : Cold.Pending w r
  same : Smooth R.letter (erase w) t k
  pos : k≤i
  low : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) → z.output<i → z.output<k
  early : ∀ j, j≤i → Attend (F.changed w) j → j≤k

namespace Approach
variable (e : Approach F w t r i k)
include e

theorem cover (lt : j≤k) (near : close F w m i j) :
    distance ((F.line t).clock s.δ k) ((F.line t).clock s.δ j) (scope m*s.δ) := by
  have early := (F.line t).ordered s.δ lt
  have direct := (F.line (erase w)).ordered s.δ e.pos
  have go := Fiber.approximate (F.line (erase w)) (F.line t) s.δ (k:=k)
    (fun l le alive =>
      have f := e.fin.smooth e.ok e.donor (e.same.shorter le) alive
      ⟨f.other,(f.same _ (Nat.le_refl _)).symm.trans alive.2⟩) lt
  have back := Fiber.approximate (F.line t) (F.line (erase w)) s.δ (k:=k)
    (fun l le alive =>
      have f := e.fin.smooth e.donor e.ok (e.same.symm.shorter le) alive
      ⟨f.other,(f.same _ (Nat.le_refl _)).symm.trans alive.2⟩) (Nat.le_refl _)
  have := stretch m s.δ
  unfold close pay distance at near
  unfold distance
  omega

theorem live (lt : j<i) (att : Attend (F.changed w) j) (near : close F w m i j) :
    raw F t m k j := by
  have le := e.early _ (Nat.le_of_lt lt) att
  have f := e.fin.smooth e.ok e.donor (e.same.shorter le) att.alive
  exact ⟨⟨f.other,(f.same _ (Nat.le_refl _)).symm.trans att.alive.2⟩,e.cover le near⟩

theorem past (g : z.Known L (erase w)) (lt : z.output<i)
    (near : close F w m i (z.atSlot s)) : PortPack.low F t m k z := by
  have lt' := e.low _ g lt
  exact ⟨g.from_smooth e.same lt',e.cover (j:=z.atSlot s)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt lt')) near⟩

end Approach

end PortPack

end
end GSH.Mixed.Cold

