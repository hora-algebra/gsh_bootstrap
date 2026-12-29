module

public import GSH.PortBridge.Plenty
public import GSH.PortBridge.Hinge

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
open GSH.Fixture.Cove
variable {f : Geom.Frame A M (Record D M V b Aux) g.d}

variable {get : Y → Header p M V (Survey D V)}

/-- Geometric and chronological hypotheses common to unilateral
receiver transfer and genuine sender initiation. -/
structure Conditions (J : Dispatching F) (E : Ledger F) (W : Lens)
    (B : GSH.Orbit.Lamp A) (Z : D.E.Coarse B.k) (l : Nat) : Prop
    extends Window J E W B Z l where
  fin : F.Final
  last : Boundary.AtLast F
  room : inwardSpace s g C (cost E l)
  marker : 22≤E.times.terminal

theorem Manifest.closed (h : Manifest J E read l shift state t ω)
    (kit : Conditions J E W B Z l)
    (g₀ : f.kind.hard=false → Protected R t t' 0 (Trial.reach g))
    (old : WellFormed L t) (new : WellFormed L t')
    (past : History L u) (ok : f.Admissible L)
    (trim : f.endTrim=shift) (loaded : f.payload.right=ω)
    (hardPrice : ω.now=state.2)
    (post : PortFront.Closing J E W a (Cove.name u f) l
      (u++f.emit++PortFront.remaining f t') v₀ v₂ S x y i) :
    v₀=if f.kind.hard then state.2 else
      (read.pass T (read.C.act (Wake.earlier L read shift state),state.2) (cutSeal t').1).2 := by
  split
  · next hard =>
    have e := post.hard kit.safe.laws hard kit.marker kit.safe.typed kit.wide.toSufficient
    rw [PortRef.gain,ite_eq_left post.right] at e
    exact e.trans ((congrArg (fun ω₁ : Incidence.Closing D M V => ω₁.now) loaded).trans hardPrice)
  · next soft =>
    rw [PortFront.remaining,ite_eq_right soft] at post
    have no : f.kind.hard=false := Bool.eq_false_iff.mpr soft
    exact h.paid (g₀ no) old new kit.fin kit.last kit.room kit.toWindow past ok no trim loaded post

end PortRight
end
end GSH.Mixed.Cold

