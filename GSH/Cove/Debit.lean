module

public import GSH.Cove.Reissue
public import GSH.Mixed.Correction

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace Cove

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


theorem new_known (ok : f.Admissible L) :
    (restart T L f).Known L (play T L f v) :=
  known (new_frame (v:=v) ok).active (new_frame (v:=v) ok).valid (new_frame (v:=v) ok).text

theorem new_debit (F : Almanac T R s C L (Record D M V b Aux))
    (S : Station K P) (reg : Pilot.Registry I num S.F.N) (step : Int)
    (onto : Onto T) (ok : f.Admissible L) :
    F.debit S reg step (play T L f v) (restart T L f).output=T.zero := by
  rw [F.effective S reg step (new_known ok) (by rfl)]
  exact onto.transport _

end Cove
end
end GSH.Fixture

