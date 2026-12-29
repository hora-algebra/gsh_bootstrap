module

public import GSH.PortPair.Paired
public import GSH.PortBridge.Walk
public import GSH.PortBridge.Selection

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

omit g₀ in
theorem projected (f : Geom.Frame A M (Record D M V b Aux × P) g.d) :
    Wire.bare f.emit=(f.mapPayload Prod.fst).emit := f.map_emit Prod.fst

omit g₀ in
def Restarts (L : Nat) (read : ((J.press E cap phi).agenda.queries L).Reader)
    (ask : Wake.Request read P) (f : Geom.Frame A M (Record D M V b Aux × P) g.d) :=
  f.kind.hard → f.kind.right=false →
    (Wake.port L read ask).gate.reset f.endTrim f.kind f.payload.1 f.payload.2=
      read.C.act ((GSH.Fixture.Cove.template (f.mapPayload Prod.fst)).script T L)

theorem clears (west : Quay R s L (forms J E read l get) z₁ f ρ)
    (resume : Restarts L read ask f)
    (hard : f.kind.hard) (none : f.kind.right=false) :
    (door).walk T z₁ f.emit =
      (read.C.act ((GSH.Fixture.Cove.template f₀).script T L),T.zero) := by
  obtain ⟨_,_,sent,entry⟩ := west.ticket
  have first := begins g₀ (west.valid.map Prod.fst) west.status none hard west.ready entry sent
  refine Prod.ext ?_ ?_
  · have e := (door).sealed T z₁ (t:=f.interior)
      (i:=f.endTrim) (u:=f.payload) f.seals_interior hard
    exact (congrArg Prod.fst e).trans (resume hard none)
  rw [((door).through T z₁ (f.through hard)).1,projected]
  exact first

theorem double (west : Quay R s L (forms J E read l get) z₁ f ρ)
    (east : Dock R L (forms J E read l get) ask state f ρ) :
    ((door).walk T z₁ (f.emit++ρ)).2=((door).walk T state ρ).2 := by
  obtain ⟨_,_,sent,entry⟩ := west.ticket
  have e := single g₀ (west.valid.map Prod.fst) west.clean west.status east.status
    west.ready entry sent
  have finish := e.price g₀.toConditions east
  apply hinge _ (x:=[]) rfl _ (fun _ => east.sign)
  rw [admitAt,List.nil_append,Wire.bare_append,projected]
  exact finish


end PortRight
end
end GSH.Mixed.Cold

