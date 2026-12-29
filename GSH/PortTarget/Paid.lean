module

public import GSH.PortTarget.Cover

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

theorem Opened.paidU (e : Opened J E a a l t v₀ S x y i)
    (safe : Safety E l (B:=B) Z) (op : Operating J E)
    (wide : Almanac.Lit W F B Z) (small : B.Q≤s.g) (enough : 1≤E.radius)
    (ex : Almanac.ExposedU W a cut y₀ q₀ r₀ brief)
    (period : q₀=(a.data.val.q.val:Int))
    (give : East A₁ E (S.script (x++y)) a.output (budget p l E.radius) δ')
    (lit : LitU F (B:=B) Z A₁ δ' cut (erase (S.script (x++y))))
    (cp : Checkpoint J E log qd S₁ base x₁ post offer.action)
    (route : Route F log qd S (x++y) q kd ka)
    (target : OnTarget post (offer.options rank).goal)
    (rq : Request J E S (x++y) a a i r q (taskU offer rank) offer.y) :
    v₀=S₁.resume J E x₁ (Dossier.rest log qd) offer.y := by
  have paid : ∃ j, Posting J E S x y i q j (taskU offer rank) a.saved.left.claim offer.y := by
    obtain ⟨_,pre,before,want⟩ := e.west
    apply rq.settle safe.laws e.balance
    intro j k at₀ _ yes
    have arr := route.at_cut at₀ (yes.reach.ord activeU).1
    exact yes.singleU safe.typed pre (give.post yes.appointment.life _)
      safe.pilots wide (fun _ => before) (fun _ => give.checks)
      ex want lit.read period small enough (fun _ => lit.lit) (cp.receive op arr target).1
  obtain ⟨j,pay⟩ := paid
  obtain ⟨first,_,_,bill⟩ := pay.ordinary safe.laws activeU
  exact e.amount.trans (bill.trans (cp.resume op (route.at_cut pay.place first) target offer.y).symm)

end PortFront
end
end GSH.Mixed.Cold

