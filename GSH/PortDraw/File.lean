module

public import GSH.PortDraw.Claim
public import GSH.EqualEnd.Soft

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

variable {bill : V} {pad : Nat}

variable {u₀ : Incidence.Program A M V D b Aux g.d}
open GSH.Fixture.Cove

structure Shifted (J : Dispatching F) (E : Ledger F) (A₁ : Solicits p) (l : Nat)
    (wa w₂ : Wire A M (Record D M V b Aux) Y g.d)
    (cut c₀ i' h₀ : Nat) (ahead : Dispatch.Out p M V) (post : Option Nat)
    (x' : Incidence.Program A M V D b Aux g.d)
    (f' : Geom.Frame A M (Record D M V b Aux) g.d)
    (v : Incidence.Program A M V D b Aux g.d) : Prop where
  anchor : Anchor F wa w₂ (x'++f'.emit) cut h₀
  alone : (Cove.name x' f').Alone L (x'++f'.emit++(cutSeal v).1)
  active : Current E A₁ l (x'++f'.emit++(cutSeal v).1) (Cove.name x' f').output
    ((cut:Int)-c₀+(Cove.name x' f').output-h₀)
  ticket : EqualEnd.Receipt F J.S (x'++f'.emit++(cutSeal v).1) (Cove.name x' f') ahead
  schedule : ∃ q, i'+cut+(Cove.name x' f').output=q+c₀+h₀ ∧
    WindowOffer F (x'++f'.emit++(cutSeal v).1)
      (F.uFirst J.S (x'++f'.emit++(cutSeal v).1) (Cove.name x' f').output) q ahead post

structure File (J : Dispatching F) (E : Ledger F) (W : Lens) (Z : D.E.Coarse B.k)
    (l : Nat) (door : Interface rho Y)
    (wd wa w₂ : Wire A M (Record D M V b Aux) Y g.d)
    (cut c₀ i' : Nat) (ahead : Dispatch.Out p M V) (post : Option Nat)
    (A₁ : Solicits p) (t u₀ : Incidence.Program A M V D b Aux g.d)
    (f : Geom.Frame A M (Record D M V b Aux) g.d) (bill : V) : Prop where
  back : Backing J E door wd c₀ i' ahead post bill
  h : ∃ ls ts wc k n₀, Labels.Assigned F Prod.fst ls ts wd wa wc c₀ cut k n₀
  ex : ∃ y₀ r₀ brief, Almanac.ExposedU W (Cove.name u₀ f) cut y₀ f.q.val r₀ brief
  yes : EqualEnd.Receipt F J.S t (Cove.name u₀ f) ahead
  old : ActiveFrame L t u₀ f w₂.bare
  lit : LitU F (B:=B) Z A₁ ((cut:Int)-c₀) cut t
  near : cut≤(Cove.name u₀ f).output+3*g.d
  marked : f.kind.hard → Shifted J E A₁ l wa w₂ cut c₀ i' (Cove.name u₀ f).output ahead post
    [] (Cove.renew T L f) w₂.bare
  normal : f.kind.hard=false → ∀ r₀, History L r₀ →
    Shifted J E A₁ l wa w₂ cut c₀ i' (Cove.name u₀ f).output ahead post r₀ f w₂.bare

def Kept (J : Dispatching F) (E : Ledger F) (W : Lens) (Z : D.E.Coarse B.k)
    (l : Nat) (door : Interface rho Y) (w₂ : Wire A M (Record D M V b Aux) Y g.d)
    (f : Geom.Frame A M (Record D M V b Aux) g.d) (bill : V) :=
  ∃ wd wa cut c₀ i' ahead post A₁ t u₀,
    File J E W (B:=B) Z l door wd wa w₂ cut c₀ i' ahead post A₁ t u₀ f bill


end PortFront
end
end GSH.Mixed.Cold

