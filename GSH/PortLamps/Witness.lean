module

public import GSH.PortLamps.Donor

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

namespace LitU
variable {K : Geom.Control R} {P₀ : Pins K} {word donor target : Word A}
    {data issued packed : Run A → Geom.Prior → Record D M V b Aux}
    {ok : WellFormed L t} {source anchor window origin leftAt rightAt deskAt : Nat}
    {a₀ : Orbit.Factors B} {C₀ : Dispatch.Clock D a₀}
    {j₀ : Int} {job : Dispatch.Instructions D M V} {Q : Fin n → Int → Prop}
    {turn : Bool} {slot : Fin n} {miss : Nat → Prop}
    {size : Sized E (l+3)} {pt : WellFormed L u}

open Relocation
theorem witness
    (winner : WinningFlight F P₀ word data t ok source window origin anchor m turn job
      (queried (inventory size ok pt source i hist r δ) F t miss source anchor m)
      C₀ Q j₀ slot leftAt)
    (mem : Remembered F t t' source (K.coord word leftAt) (Dispatch.bit s turn))
    (lamp : P₀.lamp=B)
    (eq : K.coord word leftAt=K.coord donor rightAt)
    (paired : TwinSuffix T K target donor deskAt rightAt packed issued v t') :
    LitU F (B:=B) C₀.coarse (listAt E l t source hist r)
      ((K.coord target deskAt:Int)-K.coord donor rightAt) (K.coord target deskAt) v :=
  (donorLight winner mem lamp eq paired.right).translate (twin paired.symm) (by omega)

end LitU

end PortFront
end
end GSH.Mixed.Cold

