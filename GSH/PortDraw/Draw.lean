module

public import GSH.PortDraw.Backing
public import GSH.PortTarget.Offer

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

theorem Opened.draw (e : Opened J E a a l t v₀ S x y i)
    (back : Backing J E door wd c₀ i' ahead post bill)
    (h : Labels.Assigned F Prod.fst ls ts wd wa wc c₀ cut k n₀)
    (fin : F.Final) (last : Boundary.AtLast F)
    (far : wireLead p≤5*((p.L.H+1)/2))
    (safe : Safety E l (B:=B) Z) (op : Operating J E)
    (wide : Almanac.Lit W F B Z) (small : B.Q≤s.g) (enough : 1≤E.radius)
    (long : 41≤p.L.H) (low : E.times.near+E.times.delay≤(p.L.H+1)/2)
    (open₀ : a.kind.hard=false)
    (ex : Almanac.ExposedU W a pad y₀ q₀ r₀ brief)
    (period : q₀=(a.data.val.q.val:Int))
    (give : East A₁ E (S.script (x++y)) a.output (budget p l E.radius) δ')
    (lit : LitU F (B:=B) Z A₁ δ' pad t)
    (ticket : EqualEnd.Receipt F J.S t a ahead)
    (window : WindowOffer F t (F.uFirst J.S t a.output) q ahead post)
    (new : t=openedTape v w₂)
    (anchor : Anchor F wa w₂ v cut h₀)
    (pos : headAt v=a.output)
    (near : cut≤h₀+3*g.d)
    (pay : i'+cut+a.output=q+c₀+h₀)
    (amount : (rho.pass T v₄ (Wire.bare (cutSeal w₂).1)).2=v₀) :
    (door.walk T v₄ w₂).2=bill := by
  obtain ⟨c₁,qd,u,w₁,v₃,code,log,S₁,base,x₁,old,prior,cost,shift,sign,cp,prev,cmp⟩ := back
  have ready := shift_window ticket.ready far near window
  have early := e.toPortIssue.ordered
  rw [←pos] at early
  have read := e.text.trans new
  obtain ⟨r,p,land⟩ := direct_cut h fin last old prior cost cp.live read anchor early
    (by rw [pos,e.text];exact ready) (by omega)
  have match₀ := e.withOffer safe op wide small enough long low open₀ ex period
    give lit cp (route_of_landing land p) ticket (recode window sign)
  rw [←cmp]
  exact (equity land cp.toLocated.in_text old read (prev.trans (amount.trans match₀).symm)).symm


end PortFront
end
end GSH.Mixed.Cold

