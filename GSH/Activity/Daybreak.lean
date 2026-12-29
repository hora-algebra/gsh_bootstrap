module

public import GSH.Activity.Radial
public import GSH.Activity.Displacements

@[expose] public section

/-! A future address can only be used once its deciding
window has ended. This test includes the coarse address when
the first marker is sufficiently distant. -/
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
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux))
open Mix.Microscopic
variable {B : GSH.Orbit.Lamp A} (Z : D.E.Coarse B.k)

def Tag (Z : D.E.Coarse B.k) (δ : Nat) (x t : Int) (l : D.E.Mark) :=
  D.E.hitY (t-x) l ∧ ((δ:Int)≤5*(t-x) → D.E.coarse Z (t-x) l)

def Daybreak (Z : D.E.Coarse B.k) (δ : Nat) (e : A) (l : D.E.Mark)
    (w : Journal A M Y d) (x j : Nat) :=
  ∃ m : Nat, Next (Compass.ray B e (Journal.erase w)) x m ∧
    (m:Int)+B.k≤j ∧ Tag (D:=D) (B:=B) Z δ x m l

theorem tagged (δ : Nat) (l : D.E.Mark) :
    Arc (fun (_ : Journal A M Y d) i j => Tag (D:=D) (B:=B) Z δ i j l) :=
  (Arc.closes D.E.Y.big _ _).two ((Arc.distant δ).two (Arc.closes (show 0<Z.order by have := B.kp;have := Z.big;omega) _ _)
    (fun a b => a → b)) And

theorem daybreak (ha : Listed A) (δ : Nat) (e : A) (l : D.E.Mark) :
    Arc (Daybreak (D:=D) (Y:=Y) (M:=M) (d:=d) (B:=B) Z δ e l) := by
  apply (((Compass.next_ray B e ha).erase.two (tagged (D:=D) (B:=B) Z δ l) And).between
    (Arc.limit B.k.toNat)).iff
  intro w i j _ _
  have := B.kp
  constructor
  · rintro ⟨m,_,_,⟨a,b⟩,c⟩;exact ⟨_,a,by omega,b⟩
  rintro ⟨m,a,b,c⟩
  have := a.2.1
  exact ⟨_,by omega,by omega,⟨a,c⟩,by omega⟩

end Almanac
end
end GSH.Mixed.Cold
