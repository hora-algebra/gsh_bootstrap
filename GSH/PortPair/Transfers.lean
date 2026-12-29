module

public import GSH.PortPair.Connection

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Mixed.Cold Mixed.PacketSpec
variable {A M V Aux I P : Type} {g : RawScale} {R : Raw A g} {L n b : Nat}
    {p : Param} {U : Beacon.Tables p} {D : Beacon.Ports U n}
    {q : Inquiry (Geom.Symbol A M (Incidence.Record D M V b Aux) g.d) I V}
    {read : q.Reader}


variable {T : Avoider.Action A M V}
open GSH.Mixed.Cold.PortRight

def Resets (T : Avoider.Action A M V) (L : Nat) (read : q.Reader) (ask : Wake.Request read P)
    (f : Frame A M (Incidence.Record D M V b Aux × P) g.d) :=
  f.kind.hard → f.kind.right=false →
    (Wake.port L read ask).gate.reset f.endTrim f.kind f.payload.1 f.payload.2=
      read.C.act ((Cove.template (f.mapPayload Prod.fst)).script T L)

def Transfers (T : Avoider.Action A M V) (R : Raw A g) (s : GSH.Sites.Scale)
    (L : Nat) (forms : Forms D read) (ask : Wake.Request read P) : Prop :=
  ∀ ⦃z f u state f' v⦄, Quay R s L forms z f u → Dock R L forms ask state f' v →
  Connects f u f' v → Resets T L read ask f →
    ((Wake.port L read ask).gate.walk T z (f.emit++u)).2 =
      ((Wake.port L read ask).gate.walk T state v).2

end
end GSH.Fixture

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

theorem Office.transfers :
    GSH.Fixture.Transfers T R s L (forms J E read l get) ask := by
  intro z f u state f' v west east distinct res
  rcases distinct with ⟨rfl,rfl⟩|⟨x,rfl,join⟩
  · exact double g₀ west east
  exact relay g₀ west east join res


end PortRight
end
end GSH.Mixed.Cold

