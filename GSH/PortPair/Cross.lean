module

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
variable (g₀ : Office J E read W B Z l get)
include g₀

theorem relay (west : Quay R s L (forms J E read l get) z₁ f (back++f'.emit++ρ))
    (east : Dock R L (forms J E read l get) ask state f' ρ)
    (join : Relay f₀ back.bare f₁)
    (resume : Restarts L read ask f) :
    ((door).walk T z₁ (f.emit++(back++f'.emit++ρ))).2=((door).walk T state ρ).2 := by
  have large : 3*g.d<L := by have := F.space.facts;omega
  have leftOk := west.valid.map Prod.fst
  have rightOk := east.valid.map Prod.fst
  have wf := west.clean
  rw [Wire.bare_append,Wire.bare_append,projected] at wf
  have mid := join.history large rightOk wf
  have clean : seals back=0 := by simpa using mid.2
  cases hard : f.kind.hard with
  | true =>
    rw [(door).walk_append,clears g₀ west resume hard join.2.1]
    apply Settles.through g₀.toConditions east clean
    rw [admitAt,Wire.bare_append,Wire.bare_append,projected]
    exact renewed g₀ join mid leftOk rightOk east.clean
  | false =>
    obtain ⟨_,_,sent,entry⟩ := west.ticket
    have e := attached g₀ join mid leftOk hard rightOk east.clean west.ready entry sent
    rw [←List.append_assoc,←List.append_assoc]
    have h : seals (f.emit++back)=0 := by simp [clean,hard]
    apply Settles.through g₀.toConditions east h
    rw [admitAt,List.append_assoc,List.append_assoc]
    simp only [Wire.bare_append,projected,List.append_assoc] at e ⊢
    exact e


end PortRight
end
end GSH.Mixed.Cold

