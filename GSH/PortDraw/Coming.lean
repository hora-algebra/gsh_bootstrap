module

public import GSH.PortDraw.File
public import GSH.PortPair.Fresh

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

structure Limits (J : Dispatching F) (E : Ledger F) (B : GSH.Orbit.Lamp A) : Prop where
  far : wireLead p≤5*((p.L.H+1)/2)
  op : Operating J E
  small : B.Q≤s.g
  enough : 1≤E.radius
  long : 121≤p.L.H
  low : E.times.near+E.times.delay≤(p.L.H+1)/2

set_option maxHeartbeats 1500000 in
theorem File.claim
    (file : File J E W (B:=B) Z l door wd wa w₂ cut c₀ i' ahead post A₁ t u₀ f bill)
    (kit : PortRight.Conditions J E W B Z l)
    (limits : Limits J E B)
    (open₀ : f'.kind.hard=false) (history : WellFormed L x')
    (same : f.q=f'.q)
    (pair : Matched L t (x'++f'.emit++w₂.bare) u₀ x' w₂.bare f f')
    (west : Cove.West (Cove.name u₀ f) (Cove.name x' f'))
    (shift : Shifted J E A₁ l wa w₂ cut c₀ i' (Cove.name u₀ f).output ahead post x' f' w₂.bare)
    (e : Opened J E (Cove.name x' f') (Cove.name x' f') l
      (x'++f'.emit++(cutSeal w₂.bare).1) (rho.pass T v₄ (cutSeal w₂.bare).1).2 S x y i) :
    (door.walk T v₄ w₂).2=bill := by
  obtain ⟨ls,ts,wc,k,n₀,h⟩ := file.h
  obtain ⟨y₀,r₀,brief,ex⟩ := file.ex
  obtain ⟨q,pay,window⟩ := shift.schedule
  exact e.claim file.back h kit.fin kit.last limits.far kit.safe limits.op kit.wide limits.small
    limits.enough (Nat.le_trans (by decide) limits.long) limits.low open₀ history ex rfl same file.yes
    pair west file.lit shift.active shift.ticket window shift.anchor rfl file.near pay (by rw [Wire.cut])


end PortFront
end
end GSH.Mixed.Cold

