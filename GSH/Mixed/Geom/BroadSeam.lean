module

public import GSH.Mixed.Geom.BroadFlight
public import GSH.Mixed.Geom.RoleSigns
public import GSH.Mixed.Geom.SmoothSpot

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}


open Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {d b₀ : Nat} {Aux : Type}
  {D : GSH.Beacon.Ports U d}
  {H : Almanac T R s C L (Record D M V b₀ Aux)}
  {P Q Z W X : Incidence.Program A M V D b₀ Aux g.d}
  {a₀ c₀ : PortRef A M V D b₀ Aux g.d}


theorem back_power (power : PowerBound R t a b) (past : Smooth R.letter t u b) :
    PowerBound R u a b := by
  rintro i j lo endAt room ⟨q,f,pos,small,per,eq⟩
  refine power i j lo endAt room ⟨q,f,pos,small,per,?_⟩
  intro n left right
  have h := past.literal (i:=n.toNat) (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤n)] at h
  rw [h]
  exact eq n left right

namespace Broad
variable (h : Broad H P i j)
include h

theorem seamed (donor : Broad H Z i' j')
    (earlier : Smooth R.letter P Q i)
    (valid : WellFormed L Q) (live : i<H.stop Q) (site : (H.line Q).site i)
    (later : RoleSeam L Q Z j j' i i')
    (span : j+Trial.reach g≤headAt Q)
    (power : PowerBound R Q j (j+Trial.reach g)) :
    Broad H Q i j := by
  refine ⟨valid,live,site,h.early,h.order,span,?_,back_power h.back earlier,power⟩
  intro a old lo hi
  by_cases lt : a.output<i
  · exact h.soft (old.from_smooth earlier.symm lt) lo hi
  obtain ⟨a',yes,move,late⟩ := later.strict old (by omega) donor.valid donor.site
  rw [move.kind]
  have := move.output
  exact donor.soft yes (by omega) (by omega)

end Broad
end
end GSH.Relocation

