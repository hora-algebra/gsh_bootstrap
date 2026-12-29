module

public import GSH.PortBridge.Manifest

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

theorem Stage.here (u rest : Incidence.Program A M V D b Aux g.d)
    (f : Geom.Frame A M (Record D M V b Aux) g.d) :
    Stage (Cove.name u f) (u++f.emit) rest f.endTrim.val :=
  ⟨(width_advance u f).symm,rfl,finish_here (u:=u) (f:=f) rfl⟩

theorem Frame_history (past : History L u) (ok : f.Admissible L)
    (soft : f.kind.hard=false) : History L (u++f.emit) := by
  refine ⟨past.1.append ?_,?_⟩
  · simpa using (WellFormed.frame ok .nil)
  simp [past.2,Frame.seals_emit,soft]

theorem Manifest.paid (h : Manifest J E read l shift state t ω)
    (g₀ : Protected R t t' 0 (Trial.reach g))
    (old : WellFormed L t) (new : WellFormed L t')
    (fin : F.Final) (last : Boundary.AtLast F)
    (room : inwardSpace s g C (cost E l))
    (kit : Window J E W B Z l)
    (past : History L u) (ok : f.Admissible L) (soft : f.kind.hard=false)
    (trim : f.endTrim=shift) (loaded : f.payload.right=ω)
    (post : PortFront.Closing J E W a (Cove.name u f) l
      (u++f.emit++(cutSeal t').1) v₀ v₂ S x y i) :
    v₀=(read.pass T (read.C.act (Wake.earlier L read shift state),state.2) (cutSeal t').1).2 := by
  subst shift
  obtain ⟨past₀,lim⟩ := Wake.observed L read f.endTrim state
  have ext := exposed (E:=E) (k:=f.endTrim.val) g₀ fin room past₀ old new
  have valid := front_segment new
  have par : LowParallel F (Wake.earlier L read f.endTrim state)
      (u++f.emit) (cutSeal t').1 f.endTrim.val :=
    ⟨fin,last,past₀,Frame_history past ok soft,valid.1,lim,current _ _⟩
  exact h ext (past₀.extend valid) kit
    ⟨post,par,Stage.here _ _ _,soft,loaded⟩

end PortRight
end
end GSH.Mixed.Cold

