module

public import GSH.PortFront.Receive
public import GSH.PortEast.Offset
public import GSH.Dispatch.Instructions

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
open Beacon
variable {k₀ i₀ m₀' r₀' : Nat}

def bundle (S : Solicits p) (size : S.Limited) : Dispatch.Lists p :=
  ⟨S.toRange,S.W,S.Z,S.prior,S.later,size.toLimited,size.past,size.future⟩

def listAt (E : Ledger F) (l : Nat)
    (t : Incidence.Program A M V D b Aux g.d) (k : Nat)
    (h : Replacement p) (r : Nat) : Solicits p :=
  array E t (budget p (l+3) E.radius) k h r 0

def anchors (size : Sized E (l+3))
    (ok : WellFormed L t) (k : Nat)
    (h : Replacement p) (r : Nat) : Dispatch.Lists p :=
  bundle (listAt E l t k h r) (size.enough ok k h r 0)

theorem Sized.mono (e : Sized E l) (f : i≤l) : Sized E i := by
  obtain ⟨k,r,g⟩ := e.bound
  refine ⟨e.fin,k,r,?_⟩
  have sm : scope (budget p i E.radius)≤scope (budget p l E.radius) := by
    unfold budget scope;omega
  have := Nat.mul_le_mul_right k sm
  unfold reserve at *
  omega

theorem listHere (h : Replacement p) (r : Nat)
    (yes : Alive (F.line t) k) : (listAt E l t k h r).prior k := by
  exact ⟨k,⟨yes,by unfold distance; omega⟩,Int.sub_zero _⟩

theorem listThere (h : Replacement p) (r : Nat)
    (yes : Alive (F.line t) k) : (listAt E l t k h r).later k := by
  exact ⟨k,⟨yes,by unfold distance; omega⟩,Int.sub_zero _⟩

end PortPack

end
end GSH.Mixed.Cold

