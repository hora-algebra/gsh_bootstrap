module

public import GSH.Bidding.Roll

@[expose] public section

/-! The unilateral weak comparisons suffice simultaneously
for the paired and unpaired possibilities. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
namespace Solicits
variable {S : Solicits p} {m : Nat}

theorem Before.weak (seen : S.Before F δ h m w a)
    (k : a.Own c L (Journal.erase w)) (opening : a.kind.left)
    (y : S.Wants (a.left-δ) a.saved.left) :
    F.Previous m w a c := by
  intro z t p n
  obtain ⟨s,r,l⟩ := seen.covers _ t p n
  rw [k.blend F.outset,PortRef.blend,ite_eq_left opening]
  split
  · exact (ItemAt.past (.pair (fix U δ _) (fix U δ _) _ _ _) l).mp
      ((y.weak _ r).2 _ _ _)
  · exact (ItemAt.past (.first (fix U δ _) (fix U δ _) _) l).mp
      ((y.weak _ r).1 _)

theorem After.weak (seen : S.After F δ h m w c)
    (k : a.Own c L (Journal.erase w)) (finish : c.kind.right)
    (y : S.Gives (c.right-δ) c.saved.right) :
    F.Following m w a c := by
  intro z t p n
  obtain ⟨s,r,l⟩ := seen.covers _ t p n
  rw [k.blend F.outset,PortRef.blend,ite_eq_left finish]
  split
  · exact (ItemAt.tests (.pair (fix U δ _) (fix U δ _) _ _ _) l).mp
      ((y.weak _ r).2 _ _)
  · exact (ItemAt.tests (.last (fix U δ _) (fix U δ _) _ _) l).mp
      ((y.weak _ r).1 _)

theorem high_left {t : Past p} (x : PacketSpec.Color p) (y : S.openTest U (i-δ) x)
    (old : S.Old U δ t) :
    ¬Beacon.Signed U t (Future.place (.high x) i) := by
  obtain ⟨f,g,k⟩ := old
  exact fun h => y _ g ((same_signed k ((fix U δ i).column _)).mpr h)

theorem high_right {t : Future p} (z : Mask p) (x : PacketSpec.Color p)
    (y : S.closeTest U (i-δ) z x) (later : S.New U δ t) :
    Beacon.Signed U (Past.atEnd (.high z x) i) t := by
  obtain ⟨f,g,k⟩ := later
  exact (same_signed ((fix U δ i).row _) k).mp (y _ g)

end Solicits
end
end GSH.Bidding
