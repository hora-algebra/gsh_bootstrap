module

public import GSH.EqualEnd.Stop

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace EqualEnd
open Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
open GSH.Dispatch GSH.Recall
variable {g : RawScale} {s : GSH.Sites.Scale} {R : Raw A g} {C : Code A M}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {E I : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {u v x t y r t' : Incidence.Program A M V D b Aux g.d}
    {a z c : PortRef A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d}

variable {r₀ : Incidence.Program A M V D b Aux g.d}
    {f' : Frame A M (Record D M V b Aux) g.d}
    {i j h h' : Nat}

namespace Matched
variable (m : Matched L t t' u r₀ v f f')
include m


theorem suffix (last : Boundary.AtLast F) (fin : F.Final)
    (present : v≠[]) (left : WellFormed L t) (right : WellFormed L t')
    (matchAt : i+endAt r₀ f'=j+endAt u f)
    (fromA : headAt u≤i) (fromB : headAt r₀≤j)
    (live : i≤F.stop t) : Boundary.Suffix F t t' i j := by
  have sz := F.space.facts
  have stop : F.stop t+j=F.stop t'+i := by
    rw [shifted fin present m.wf m.first,shifted fin present m.wf m.second]
    omega
  have len : headAt t+j=headAt t'+i := by have := m.same_tail.lengths;omega
  have on (z : Nat) (pos : 0<z) : observed T R t (i+z)=observed T R t' (j+z) :=
    m.signals T R F.space (by omega) (by omega) (by omega)
  refine ⟨left,right,?_,on,⟨live,show j≤F.stop t' by omega,stop,len,fun z h => on z (by omega)⟩,
    ?_,?_⟩
  · rw [last,last]
    omega
  · intro z late _ pos
    obtain ⟨l,atCut,bit⟩ := m.port left (by omega) (i:=i+z) (j:=j+z)
      (by omega) (by omega) pos
    rw [← Nat.add_assoc, ← Nat.add_assoc] at atCut
    exact .inl ⟨l,Nat.add_right_cancel atCut,bit⟩
  · intro z late _ pos
    obtain ⟨l,atCut,bit⟩ := m.symm.port right (by omega) (i:=j+z) (j:=i+z)
      (by omega) (by omega) pos
    rw [← Nat.add_assoc, ← Nat.add_assoc] at atCut
    exact .inl ⟨l,Nat.add_right_cancel atCut,bit⟩

end Matched

theorem seam (rel : Boundary.Suffix F t t' i j) : F.seam t i=F.seam t' j := by
  have h := rel.grid (x:=i) (by have := F.P.nonnegative;omega)
  rw [show (i:Int)+((j:Int)-i)=j by omega] at h
  simp only [Almanac.seam,Mix.Tiles.top,h,Mix.Tiles.Tile.move]
  omega

end EqualEnd
end
end GSH.Fixture

