module

public import GSH.Mixed.HHSignOff

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {h i₀ key y₀ p₀ : Nat}
namespace Dossier



namespace Speaker
variable (k₀ : Speaker E S t key .slot i j)
include k₀

theorem tell (typed : Archive.Typed E) (one : One t)
    (won : S.Granted J E t key t.length d₀) (done : d₀.plan.mode=Pay.Mode.terminalV) :
    ∃ k o, FirstGap t k ∧
      SignOff J E (S.script t) S.start S.first i (S.position t k) o ∧
      d₀=Almanac.payoff (T:=T) t k t.length o := by
  have term := (won.end_eq done).2
  have time := won.checks.toTimely
  have a : ((S.sample J E t).request key).terminal=true := by
    rw [show (S.sample J E t).request key=_ from Dispatching.charge (A:=Capsule.still _) won.applied]
    simp only [Shots.report,done,decide_true]
  obtain ⟨back,forward⟩ :=
    (terminal_checks _ _ _ won.signal time a (k₀.role_eq J)).mp won.checks
  have cap := ((k₀.finalTime won.valid won.applied one term done).mp time).2
  have view := (k₀.checksAtEnd won.valid won.applied one term done).mpr forward
  obtain ⟨k,o,d,u,rfl⟩ := won.applied
  have before := k₀.early d
  have g₀ := u.2.2.1
  have end₀ := u.term done
  have current := (k₀.checks_before typed won.valid g₀ before).mpr ⟨d,back⟩
  rcases current with ⟨bad,_⟩|⟨kind,rfl,allow,call⟩
  · contradiction
  exact ⟨k,o,g₀,⟨won.valid,k₀.left.1,(slot_kind _).mp kind,allow,call,before,
    (bounds ..).2,u.2.1,end₀.2.2,cap,view⟩,rfl⟩

end Speaker

end Dossier
end
end GSH.Mixed.Cold

