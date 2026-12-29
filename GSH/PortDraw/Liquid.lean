module

public import GSH.PortDraw.Coming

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


namespace PortRight
open PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {u₀ u₁ rest : Incidence.Program A M V D b Aux g.d}
    {k₀ k₁ : Nat} {ω : Incidence.Closing D M V} {π : LowPlan p M V}
    {name : VName p}

variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {z₀ : V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {read : ((J.press E cap phi).agenda.queries L).Reader}


open GSH.Fixture
variable {shift : Fin (3*g.d+1)} {state : read.Display}

variable {get : Y → Header p M V (Survey D V)}

variable {P : Type} {ask : Wake.Request read P}
    {ρ back ξ : Wire A M (Record D M V b Aux) P g.d}
    {f : Geom.Frame A M (Record D M V b Aux × P) g.d}
    {z₁ : read.Display}
local notation "f₀" => f.mapPayload Prod.fst
local notation "door" => Handoff.gate (Wake.port L read ask)

variable {f' : Geom.Frame A M (Record D M V b Aux × P) g.d}
local notation "f₁" => f'.mapPayload Prod.fst
open GSH.Fixture.Cove GSH.Fixture.EqualEnd
variable (g₀ : Office J E read W B Z l get)
include g₀

variable {bill : V}

set_option maxHeartbeats 2000000 in
theorem liquid (limits : Limits J E B)
    (west : Quay R s L (forms J E read l get) z₁ f ρ)
    (resume : Restarts L read ask f)
    (kept : Kept J E W (B:=B) Z l (door) ρ f₀ bill) :
    ((door).walk T z₁ (f.emit++ρ)).2=bill := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a⟩ := kept
  rw [(door).walk_append]
  by_cases hard : f.kind.hard
  · have none : f.kind.right=false := a.yes.used.2.1
    rw [clears g₀ west resume hard none]
    have shift := a.marked hard
    obtain ⟨_,opened⟩ := afresh J E l g₀.test g₀.cover g₀.safe.laws read
      (west.valid.map Prod.fst) west.clean (Or.inl ⟨shift.alone,rfl⟩)
    exact a.claim (f':=Cove.renew T L (f₀)) g₀.toConditions limits rfl .nil rfl
      (softened T a.old none west.clean) (new_match west.status none) shift opened
  obtain ⟨u₀,hist,eq⟩ := west.ready
  obtain ⟨_,_,sent,entry⟩ := west.ticket
  have soft : (f₀).kind.hard=false := Bool.eq_false_iff.mpr hard
  have shift := a.normal soft u₀ hist
  have ord : remaining (f₀) ρ.bare=(cutSeal ρ.bare).1 := ite_eq_right hard
  have own : (Cove.name u₀ (f₀)).Own (Cove.name u₀ (f₀)) L
      (u₀++(f₀).emit++remaining (f₀) ρ.bare) := by
    rw [ord];exact Or.inl ⟨shift.alone,rfl⟩
  obtain ⟨_,_,_,_,opened⟩ := Emitted.opened (read:=read) (get:=get) (state:=z₁) (f:=(f₀)) sent g₀.test g₀.cover g₀.decode g₀.safe.laws
    entry west.status eq hist (west.valid.map Prod.fst) west.clean own
  rw [first_seal,ord,read.pass_append] at opened
  rw [(door).plain (t:=f.emit) T z₁ (by rw [Frame.seals_emit,ite_eq_right hard]),projected]
  exact a.claim g₀.toConditions limits soft hist.1 rfl
    ⟨a.old,⟨rfl,a.old.active,a.old.valid⟩,west.clean,rfl,rfl,Iff.rfl⟩
    ⟨rfl,rfl,rfl,rfl⟩ shift opened


end PortRight
end
end GSH.Mixed.Cold

