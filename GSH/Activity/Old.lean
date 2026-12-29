module

public import GSH.Activity.Finish
public import GSH.Mixed.Disclosed

@[expose] public section

/-! Every retrospective pilot is determined on the recorded
past of the actual visit. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
namespace CommonSite
variable {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    (e : CommonSite F r w v q)
include e

theorem arrival (k : F.RegularArrival w j) (y : j≤q) : F.RegularArrival v j := by
  refine ⟨(e.same_visit y).mp k.1,?_⟩
  rcases k.2 with a|⟨i,t,p,n⟩
  · exact .inl (((e.raw.pick 0).eq (by omega)).symm.trans a)
  exact .inr ⟨_,t,(e.same_visit (Nat.le_trans (Nat.le_of_lt t) y)).mp p,
    ((e.raw.next (i:=i) (.inl rfl)).eq (by omega)).symm.trans n⟩

theorem prev (k : F.Prev w i j) (y : i≤q) : F.Prev v i j := by
  have j0 := Nat.le_trans (Nat.le_of_lt k.1) y
  exact ⟨k.1,e.arrival k.2.1 j0,by rw [←e.same_block y,←e.same_block j0];exact k.2.2⟩

theorem prior (k : F.Prior h w i j) (y : i≤q) : F.Prior h v i j := by
  have j0 := Nat.le_trans (Nat.le_of_lt k.1) y
  exact ⟨k.1,(e.same_visit j0).mp k.2.1,by rw [←e.same_block y,←e.same_block j0];exact k.2.2⟩

theorem west {x : Int} {u : D.W.Raw}
    (k : F.UsesWest h x u w i) (y : i≤q) : F.UsesWest h x u v i :=
  fun j m => k j (e.symm.prior m y)

theorem opened (k : F.OpenOK h w a) (y : a.output≤q) : F.OpenOK h v a := by
  refine ⟨e.second,?_⟩
  have g := k.2
  cases t : a.west with
  | some j =>
    rw [t] at g
    exact e.west g y
  | none =>
    rw [t] at g
    obtain ⟨z,l,⟨p,b,m⟩,c⟩ := g
    exact ⟨z,l,⟨p,e.prev b y,m⟩,e.west c y⟩

end CommonSite
end
end GSH.Mixed.Cold
