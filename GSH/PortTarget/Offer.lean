module

public import GSH.PortTarget.Paid
public import GSH.EqualEnd.Receipt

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
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

open GSH.Fixture GSH.Settling

variable {ahead : Dispatch.Out p M V}

theorem Opened.withOffer (e : Opened J E a a l t v₀ S x y i)
    (safe : Safety E l (B:=B) Z) (op : Operating J E)
    (wide : Almanac.Lit W F B Z) (small : B.Q≤s.g) (enough : 1≤E.radius)
    (long : 41≤p.L.H) (low : E.times.near+E.times.delay≤(p.L.H+1)/2)
    (open₀ : a.kind.hard=false)
    (ex : Almanac.ExposedU W a cut y₀ q₀ r₀ brief)
    (period : q₀=(a.data.val.q.val:Int))
    (give : East A₁ E (S.script (x++y)) a.output (budget p l E.radius) δ')
    (lit : LitU F (B:=B) Z A₁ δ' cut t)
    (cp : Checkpoint J E log qd S₁ base x₁ post ahead.1.action)
    (route : Route F log qd S (x++y) q kd ka)
    (ticket : EqualEnd.Receipt F J.S t a ahead)
    (window : WindowOffer F t (F.uFirst J.S t a.output) q ahead post) :
    v₀=S₁.resume J E x₁ (Dossier.rest log qd) ahead.1.y := by
  rw [←e.text] at ticket window lit
  obtain ⟨r,rank,timely,_,address,named,target⟩ :=
    window.registered ticket.ready (Cold.Pending.clear S.past (x++y)) e.toPortIssue.ordered long
  have rq := e.toPortIssue.requestU (tag:=ahead.2) timely named open₀ ex.angle.2
    ticket.paid address low
  exact e.paidU safe op wide small enough ex period give lit cp route target rq


end PortFront
end
end GSH.Mixed.Cold

