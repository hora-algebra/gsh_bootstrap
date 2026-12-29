module

public import GSH.PortRight.Offer
public import GSH.Wake.Berth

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

/-- The displayed receiver state determines its own past.  Its
prescription for all short receivers is chosen at the unaltered suffix. -/
def Manifest (J : Dispatching F) (E : Ledger F)
    (read : ((J.press E cap phi).agenda.queries L).Reader)
    (l : Nat) (shift : Fin (3*g.d+1)) (state : read.Display)
    (t : Incidence.Program A M V D b Aux g.d) (ω : Incidence.Closing D M V) :=
  Carries J E read l (Wake.earlier L read shift state) (cutSeal t).1 shift.val state.2 ω

theorem Supply.assign (supply : Supply J E read l m)
    (shift : Fin (3*g.d+1)) (state : read.Display)
    (ok : WellFormed L t) (ch : Adjustment D M V) :
    ∃ ω, Manifest J E read l shift state t (ch.apply ω) := by
  obtain ⟨history,trim⟩ := Wake.observed L read shift state
  exact supply.offer history (front_segment ok) (Nat.le_of_lt_succ shift.isLt) trim state.2 ch

theorem exposed (guard : Protected R t t' 0 (Trial.reach g)) (fin : F.Final)
    (room : inwardSpace s g C (cost E l))
    (history : History L u₀) (old : WellFormed L t) (new : WellFormed L t') :
    Exposed E l u₀ (cutSeal t).1 (cutSeal t').1 k := by
  rcases guard.segment with ⟨e,h⟩|h
  · exact .inl ⟨e,.inl h⟩
  exact .inr ((h.prepend u₀).inward fin room (history.extend (front_segment old)).1
    (history.extend (front_segment new)).1 (Nat.le_add_right ..))

end PortRight
end
end GSH.Mixed.Cold

