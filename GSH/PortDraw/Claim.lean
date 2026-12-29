module

public import GSH.PortDraw.Draw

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

variable {u₀ v₁' : Incidence.Program A M V D b Aux g.d}

def Current (E : Ledger F) (A₁ : Solicits p) (l : Nat)
    (t : Incidence.Program A M V D b Aux g.d) (m : Nat) (δ : Int) :=
  ∀ (w : Journal A M (Record D M V b Aux) g.d) (r : Nat),
    t=erase w → r≤m → Cold.Pending w r →
      PortPack.East A₁ E w m (budget p l E.radius) δ


open GSH.Fixture.Cove
local notation "src" => (Cove.name u₀ f)
local notation "dst" => (Cove.name x' f')
local notation "pilot" => (x'++f'.emit++(Prod.fst (cutSeal v)))

set_option maxHeartbeats 1200000 in
theorem Opened.claim (e : Opened J E dst dst l pilot v₀ S x y i)
    (back : Backing J E door wd c₀ i' ahead post bill)
    (h : Labels.Assigned F Prod.fst ls ts wd wa wc c₀ cut k n₀)
    (fin : F.Final) (last : Boundary.AtLast F)
    (far : wireLead p≤5*((p.L.H+1)/2))
    (safe : Safety E l (B:=B) Z) (op : Operating J E)
    (wide : Almanac.Lit W F B Z) (small : B.Q≤s.g) (enough : 1≤E.radius)
    (long : 41≤p.L.H) (low : E.times.near+E.times.delay≤(p.L.H+1)/2)
    (open₀ : f'.kind.hard=false) (history : WellFormed L x')
    (ex : Almanac.ExposedU W src cut y₀ q₀ r₀ brief)
    (period : q₀=(f.q.val:Int)) (same : f.q=f'.q)
    (yes : EqualEnd.Receipt F J.S t src ahead)
    (pair : Matched L t (x'++f'.emit++v) u₀ x' v f f')
    (west : Cove.West src dst)
    (lit : LitU F (B:=B) Z A₁ ((cut:Int)-c₀) cut t)
    (active : Current E A₁ l pilot (dst).output ((cut:Int)-c₀+(dst).output-(src).output))
    (ticket : EqualEnd.Receipt F J.S pilot dst ahead)
    (window : WindowOffer F pilot (F.uFirst J.S pilot (dst).output) q ahead post)
    (anchor : Anchor F wa w₂ (x'++f'.emit) cut (src).output)
    (suffix : w₂.bare=v)
    (near : cut≤(src).output+3*g.d)
    (pay : i'+cut+(dst).output=q+c₀+(src).output)
    (amount : (rho.pass T v₄ (Wire.bare (cutSeal w₂).1)).2=v₀) :
    (door.walk T v₄ w₂).2=bill := by
  have give := active _ S.first e.text.symm e.toPortIssue.ordered (Cold.Pending.clear S.past (x++y))
  obtain ⟨j,r,h₁⟩ := lit.episode wide fin small (by omega) yes ex period west pair history rfl ticket window
  have text : pilot=openedTape (x'++f'.emit) w₂ := by rw [openedTape,←suffix,Wire.cut]
  rw [same] at period
  exact e.draw back h fin last far safe op wide small enough long low open₀ r period
    give h₁ ticket window text anchor (width_advance x' f') near pay amount


end PortFront
end
end GSH.Mixed.Cold

