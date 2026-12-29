module

public import GSH.PortBridge.Delivered
public import GSH.PortBridge.Dock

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

theorem received (hit : Dock R L (forms J E read l get) ask state f ρ)
    (kit : Conditions J E W B Z l)
    (past : History L u)
    (post : PortFront.Closing J E W a (Cove.name u f₀) l
      (u++(f₀).emit++PortFront.remaining f₀ ρ.bare) v₀ v₂ S x y i) :
    v₀=if f.kind.hard then state.2 else admitAt T read state ρ := by
  obtain ⟨donor,ok,sign,guard⟩ := hit.ticket
  have e := Manifest.closed (E:=E) (J:=J) (read:=read)
    (state:=state) (shift:=f.endTrim) (t:=donor)
    (ω:=f.payload.1.right) sign kit guard ok hit.clean past
      (hit.valid.map Prod.fst) rfl rfl hit.price post
  rw [hit.ready.equal] at e
  exact e

theorem moved (hit : Dock R L (forms J E read l get) ask state f ρ)
    (kit : Conditions J E W B Z l)
    (past : History L u) (plain : seals back=0)
    (post : PortFront.Closing J E W a (Cove.name u f₀) l
      (u++(f₀).emit++PortFront.remaining f₀ ρ.bare)
      (admitAt T read z₁ (back++f.emit++ρ)) v₂ S x y i) :
    ((door).walk T z₁ (back++f.emit++ρ)).2=((door).walk T state ρ).2 :=
  hinge _ plain (received hit kit past post) (fun _ => hit.sign)


end PortRight
end
end GSH.Mixed.Cold

