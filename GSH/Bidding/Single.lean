module

public import GSH.Bidding.Sides

@[expose] public section

/-! An exposed age uses the true opposing cut in every
signed test, including the ordinary comparisons. -/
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
variable {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    (cut : Nat) {t : Int}

theorem advance (e : EqAt U 0 x y) (δ : Int) : EqAt U δ (x-δ) y :=
  congr_sub (EqAt.zero.mp e) rfl

namespace OnLeft
variable (w0 : a.Own a L (Journal.erase w))
    (ex : Almanac.ExposedV W a cut y₀ q₀ r₀ brief)
    (wide : Almanac.Sufficient W F) (offered : S.left U (cut-δ))
include ex wide offered

theorem loses {t : Past p} (old : S.Old U δ t) : ¬Beacon.Signed U t a.column := by
  obtain ⟨f,e,k⟩ := old
  have r := advance (ex.same_column wide) δ
  rw [PortRef.column,Record.column,ite_eq_right (by rw [ex.angle.1];decide)]
  exact fun b => offered.1 _ e ((same_signed k (r.column _)).mpr b)

include w0 in
theorem passes (seen : S.Before F δ h m w a) : F.Previous m w a a := by
  intro z t p n
  obtain ⟨s,r,l⟩ := seen.covers _ t p n
  rw [w0.blend F.outset,PortRef.blend,ite_eq_right (by rw [ex.angle.1];decide)]
  exact (ItemAt.past (.last (fix U δ _) (advance (ex.same_column wide) δ) _ _) l).mp
    (offered.2 _ r _ _ _)

end OnLeft
namespace OnRight
variable (w0 : a.Own a L (Journal.erase w))
    (ex : Almanac.ExposedU W a cut y₀ q₀ r₀ brief)
    (wide : Almanac.Sufficient W F) (offered : S.right U (cut-δ))
include ex wide offered

theorem wins {t : Future p} (later : S.New U δ t) : Beacon.Signed U a.row t := by
  obtain ⟨f,e,k⟩ := later
  have r := advance (ex.same_row wide) δ
  rw [PortRef.row,Record.row,ite_eq_right (by rw [ex.angle.2];decide)]
  exact (same_signed (r.row _) k).mp (offered.1 _ e)

include w0 in
theorem passes (seen : S.After F δ h m w a) : F.Following m w a a := by
  intro z t p n
  obtain ⟨s,r,l⟩ := seen.covers _ t p n
  rw [w0.blend F.outset,PortRef.blend,ite_eq_left ex.angle.1,ite_eq_right (by rw [ex.angle.2];decide)]
  exact (ItemAt.tests (.first (fix U δ _) (advance (ex.same_row wide) δ) _) l).mp
    (offered.2 _ r _ _)

end OnRight
end Solicits
end
end GSH.Bidding
