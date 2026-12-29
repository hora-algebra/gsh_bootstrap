module

public import GSH.PortDraw.Shift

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

variable {wd wa wc : Wire A M (Record D M V b Aux) Y g.d}
    {ls ts : Incidence.Program A M V D b Aux g.d}
    {n₀ slack h₀ offset : Nat} {code : Option Nat}

variable {bill : V}

def Backing (J : Dispatching F) (E : Ledger F)
    (door : Interface rho Y)
    (wd : Wire A M (Record D M V b Aux) Y g.d)
    (c₀ i' : Nat) (ahead : Dispatch.Out p M V) (post : Option Nat) (bill : V) : Prop :=
  ∃ (c₁ qd : Nat) (u : Incidence.Program A M V D b Aux g.d) (w₁ : Wire A M (Record D M V b Aux) Y g.d) (v₃ : rho.Display)
      (code : Option Nat), ∃ log S₁ base x₁,
    erase log=openedTape u w₁ ∧ Joining.Earlier L wd w₁ u c₀ c₁ ∧
    (F.line (erase log)).clock s.δ c₁+wireLead p*s.δ≤(F.line (erase log)).clock s.δ qd ∧
    qd+c₀=i'+c₁ ∧ (post=none ↔ code=none) ∧
    Checkpoint J E log qd S₁ base x₁ code ahead.1.action ∧
    (rho.pass T v₃ (Wire.bare (cutSeal w₁).1)).2=S₁.resume J E x₁ (Dossier.rest log qd) ahead.1.y ∧
    (door.walk T v₃ w₁).2=bill


theorem backing (old : erase log=openedTape u w₁)
    (prior : Joining.Earlier L wd w₁ u c₀ c₁)
    (good : Recipient F (erase log) c₁ qd ahead code slack)
    (live : (F.line (erase log)).pick (gate s ahead c₁)<F.stop (erase log))
    (long : wireLead p≤5*((p.L.H+1)/2))
    (shift : qd+c₀=i'+c₁) (sign : post=none ↔ code=none)
    (cp : Checkpoint J E log qd S₁ base x₁ code ahead.1.action)
    (prev : (rho.pass T v₃ (Wire.bare (cutSeal w₁).1)).2=S₁.resume J E x₁ (Dossier.rest log qd) ahead.1.y)
    (cost : (door.walk T v₃ w₁).2=bill) :
    Backing J E door wd c₀ i' ahead post bill := by
  have paid := (Landed.forward_cost good live long (by rw [Almanac.permitted,old];exact prior.segment.1)).2
  exact ⟨_,_,_,_,_,_,_,_,_,_,old,prior,paid,shift,sign,cp,prev,cost⟩


end PortFront
end
end GSH.Mixed.Cold

