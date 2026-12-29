module

public import GSH.PortLamps.Witness
public import GSH.Whole.Wire
public import GSH.Mixed.Geom.WirePayment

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
    {hist : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

open GSH.Fixture GSH.Fixture.EqualEnd Mix.Microscopic
variable {d₀ d₁ : Int} {i' c₀ c₁ : Nat} {lam : D.E.Mark}

open GSH.Settling
variable {ahead : Dispatch.Out p M V}
    {x' : Incidence.Program A M V D b Aux g.d}
    {f f' : Geom.Frame A M (Record D M V b Aux) g.d}

open GSH.Joining
variable {Y Fields : Type} {Q : Inquiry (Symbol A M (Record D M V b Aux) g.d) Fields V}
    {rho : Q.Reader} {door : Interface rho Y}
    {v₃ v₄ : rho.Display}
    {w₁ w₂ : Wire A M (Record D M V b Aux) Y g.d}

theorem route_of_landing (land : Landed F log qd S t w₁ w₂ i kd ka) (place : S.position t i=q) :
    Route F log qd S t q kd ka :=
  ⟨land.later,land.past,land.eq.trans (by rw [place]),land.far⟩

theorem equity (land : Landed F log qd S t w₁ w₂ i kd ka)
    (live : qd≤headAt (erase log)) (old : erase log=openedTape u w₁)
    (new : erase (S.script t)=openedTape v w₂)
    (amount : (rho.pass T v₃ (Wire.bare (cutSeal w₁).1)).2=
              (rho.pass T v₄ (Wire.bare (cutSeal w₂).1)).2) :
    (door.walk T v₃ w₁).2=(door.walk T v₄ w₂).2 := by
  apply GSH.Whole.resumeAt (F:=F) (i:=kd) (j:=ka) (l:=u) (r:=v) _ _ amount
  · exact ⟨old ▸ new ▸ land.later,land.outside,land.unread⟩
  rw [←old]
  exact Nat.lt_of_lt_of_le land.toArriving.late live


end PortFront
end
end GSH.Mixed.Cold

