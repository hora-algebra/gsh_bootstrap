module

public import GSH.PortFront.Receive
public import GSH.PortEast.Offset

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


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

def ReadyV (E : Ledger F) (l : Nat)
    (w : Journal A M (Record D M V b Aux) g.d)
    (c : PortRef A M V D b Aux g.d) :=
  ∃ (δ : Int) (A₁ : Solicits p), East A₁ E w c.output (budget p l E.radius) δ ∧
    A₁.Gives (c.right-δ) c.saved.right

structure Safety (E : Ledger F) (l : Nat) (Z : D.E.Coarse B.k) : Prop where
  laws : Laws T
  typed : Archive.Typed E
  pilots : E.pilot=F.pilots (B:=B) Z l

theorem Opened.pair (e : Opened J E a c l t v₀ S x y i)
    (rq : Request J E S (x++y) a c i r q m₀ v₁)
    (safe : Safety E l (B:=B) Z) (right : c.kind.right)
    (ready : ReadyV E l (S.script (x++y)) c) :
    ∃ j, Posting J E S x y i q j m₀ a.saved.left.claim v₁ := by
  obtain ⟨_,pre,before,want⟩ := e.west
  obtain ⟨_,_,give,granted⟩ := ready
  apply rq.settle safe.laws e.balance
  intro j k _ _ yes
  exact yes.pair safe.typed pre (give.post yes.appointment.life _)
    safe.pilots e.left right want granted (fun _ => before) (fun _ => give.checks)

end PortFront
end
end GSH.Mixed.Cold

