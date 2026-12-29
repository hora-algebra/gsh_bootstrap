module

public import GSH.PortBridge.HingeV
public import GSH.PortPair.Link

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

open GSH.Fixture.Cove
variable {f f' : Geom.Frame A M (Record D M V b Aux) g.d}


structure Office (J : Dispatching F) (E : Ledger F)
    (read : ((J.press E cap phi).agenda.queries L).Reader)
    (W : Lens) (B : GSH.Orbit.Lamp A) (Z : D.E.Coarse B.k) (l : Nat)
    (get : Y → Header p M V (Survey D V)) : Prop
    extends Conditions J E W B Z l where
  test : ((J.press E cap phi).agenda.queries L).Tests
  cover : Covered J E cap
  decode : Accurate cap (Permit E l) phi get

def Settles (J : Dispatching F) (E : Ledger F) (W : Lens) (l : Nat)
    (f : Geom.Frame A M (Record D M V b Aux) g.d)
    (v : Incidence.Program A M V D b Aux g.d) (v₀ : V) :=
  ∃ u, History L u ∧
    ∃ a v₂ S x y i, PortFront.Closing J E W a (Cove.name u f) l
      (u++f.emit++PortFront.remaining f v) v₀ v₂ S x y i

variable {P : Type} {ask : Wake.Request read P}
    {ρ : Wire A M (Record D M V b Aux) P g.d}
    {slot : Geom.Frame A M (Record D M V b Aux × P) g.d}

theorem Settles.price (e : Settles J E W l (slot.mapPayload Prod.fst) ρ.bare v₀)
    (kit : Conditions J E W B Z l)
    (hit : Dock R L (forms J E read l get) ask state slot ρ) :
    v₀=if slot.kind.hard then state.2 else admitAt T read state ρ := by
  obtain ⟨_,old,_,_,_,_,_,_,post⟩ := e
  exact received hit kit old post

theorem Settles.through (kit : Conditions J E W B Z l)
    (hit : Dock R L (forms J E read l get) ask state slot ρ)
    {z₁ : read.Display} {a : Wire A M (Record D M V b Aux) P g.d}
    (none : seals a=0)
    (e : Settles J E W l (slot.mapPayload Prod.fst) ρ.bare
      (admitAt T read z₁ (a++slot.emit++ρ))) :
    let H := (Wake.port L read ask).gate
    (H.walk T z₁ (a++slot.emit++ρ)).2=(H.walk T state ρ).2 :=
  hinge _ none (e.price kit hit) (fun _ => hit.sign)


end PortRight
end
end GSH.Mixed.Cold

