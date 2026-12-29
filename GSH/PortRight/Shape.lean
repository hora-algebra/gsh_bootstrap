module

public import GSH.PortRight.Cover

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


/-- Placement and chronological requirements used to issue the donor response. -/
structure Supply (J : Dispatching F) (E : Ledger F)
    (read : ((J.press E cap phi).agenda.queries L).Reader) (l m : Nat) : Prop where
  sizes : Sized E l
  active : Operating J E
  hv : Listed V
  rates : 4*(E.times.near+23)≤E.radius
  buffer : 100*(vWindow E+1)≤p.L.d
  fresh : J.minV≤m
  enough : E.times.near+E.times.delay≤m
  room : p.L.d+23≤E.times.terminal
  later : Forward E
  rules : HasV J E read m

def Exposed (E : Ledger F) (l : Nat)
    (u₀ t t' : Incidence.Program A M V D b Aux g.d) (k : Nat) :=
  (t=t' ∧ (Through t ∨ capAt F u₀ t k<F.stop (u₀++t))) ∨
  Inward F (u₀++t) (u₀++t') (headAt u₀) (cost E l)

/-- The promised equivalent action is quantified over every actual
soft use and every admissible extension through the protected region.
The pre-state and observer of the right are independent of the sending
port (which could be a high sender). -/
def Carries (J : Dispatching F) (E : Ledger F)
    (read : ((J.press E cap phi).agenda.queries L).Reader) (l : Nat)
    (u₀ t : Incidence.Program A M V D b Aux g.d) (k : Nat) (z₀ : V)
    (ω : Incidence.Closing D M V) :=
  ∀ ⦃t'⦄, Exposed E l u₀ t t' k → Segment L (u₀++t') →
  ∀ ⦃W B Z⦄, Window J E W B Z l →
  ∀ ⦃a c u₁ v₀ v₂ S x y i⦄, Actual J E W a c l u₀ u₁ t' k ω v₀ v₂ S x y i →
      v₀=(read.pass T (read.C.act u₀,z₀) t').2


end PortRight
end
end GSH.Mixed.Cold

