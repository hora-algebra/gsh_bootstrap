module

public import GSH.PortPaper.Low
public import GSH.PortSignal.Mixer
public import GSH.Mixed.Signaled
public import GSH.Mixed.Hazard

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


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {Θ η : Nat}

theorem idleV (e : Waiting J E u y S x) (own : a.Own a L (u++y))
    (visit : BeforeV F (S.script (x++y)) (headAt u) a.output)
    (safe : ∀ m, ¬S.Hazard J E (x++y) Θ η (E.beat S.past (x++y) x.length) m) :
    PortIssue J E S (x++y) a a (S.portAt (x++y) a) := by
  rw [←e.script] at own
  have early : S.first≤a.output := by
    have hi := Nat.le_of_lt visit.late
    rw [←e.head] at hi
    exact Nat.le_trans (bounds _ _ _).1 hi
  obtain ⟨at_gap,launch,strict⟩ := e.arrived.port own.start.1 early
  refine ⟨e.arrived,own,at_gap,launch,?_⟩
  intro i j d won bad
  have bound : x.length<j := Nat.lt_of_not_ge fun h => e.quiet won (by omega)
  have regular : d.plan.mode≠Pay.Mode.terminalV := by
    intro term
    have e := (won.end_eq term).1
    omega
  have receive := won.ordinary regular
  have bottom : headAt u<S.position (x++y) j := by
    rw [←e.head]
    exact point_strict S.past receive.1 bound
  have upper : S.position (x++y) j<a.output := by
    have le : S.position (x++y) j≤a.output := by
      rw [←launch]
      exact point_order _ _ (Nat.le_of_lt_succ bad)
    apply Nat.lt_of_le_of_ne le
    intro eq
    have hi := (own.start.1.halt F.space).2
    have no := empty_interval (F:=F) own.start.1 e.arrived.valid hi (Nat.le_refl _)
    exact no (eq ▸ receive.2.2.2)
  by_cases gen : d.plan.aim.general
  · have eq : E.beat S.past (x++y) j=E.beat S.past (x++y) x.length := by
      rw [beat_read E e.arrived.valid,beat_read E e.arrived.valid,e.head]
      exact Nat.le_antisymm
        (Nat.le_trans ((F.changed _).label_mono (Nat.le_of_lt upper)) (Nat.le_of_eq visit.equal))
        ((F.changed _).label_mono (Nat.le_of_lt bottom))
    exact safe _ (won.hazard gen (by omega) (by omega) (by omega))
  obtain ⟨_,_,_,_,r,m⟩ := won.motion regular
  exact visit.gap _ bottom upper (m.ordinary r (Bool.eq_false_iff.mpr gen))


end PortFront
end
end GSH.Mixed.Cold

