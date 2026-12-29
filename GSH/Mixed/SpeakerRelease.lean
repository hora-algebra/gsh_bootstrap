module

public import GSH.Mixed.SpeakerTest

@[expose] public section

/-! Soundness and completeness of the coordinate description
for a positive payment. -/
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
variable (k₀ : Speaker E S t key role i j)
include k₀


theorem ready (plain : d₀.plan.mode≠Pay.Mode.terminalV) :
    Shots.ready F S.past (E.times.near+E.times.delay) t key h d₀ ↔
      (role=.old ∨ block (F.changed (S.script t)) i+(E.times.near+E.times.delay)≤
        block (F.changed (S.script t)) (S.position t h)) := by
  simp only [Shots.ready,plain,false_or,k₀.old_iff,←k₀.at_index]
  rfl

theorem release (typed : Archive.Typed E) (start : FirstGap t k) (ending : FirstGap t h)
    (d : Hearing J E (S.script t) S.start S.first role i j (S.position t k) (S.position t h) o)
    (allow : S.admitted F t h o.plan) :
    S.Granted J E t key h (Almanac.payoff (T:=T) t k h o) := by
  let b := Almanac.payoff (T:=T) t k h o
  obtain ⟨draw,past⟩ := (k₀.checks_before typed d.ok start d.early).mp d.issue
  have normal : b.plan.mode≠Pay.Mode.terminalV :=
    fun l => d.target.open ((Mandate.terminal d.regular).mp l)
  have all : J.applyFor E S.past S.start t key h b :=
    ⟨k,o,draw,⟨d.ok,d.regular,start,.inl ⟨ending,d.seat,d.target⟩⟩,rfl⟩

  have signal := (k₀.shown J).mpr d.source
  have time := (k₀.punctual d.ok all normal ending
    (Nat.lt_of_le_of_lt d.past (Nat.lt_of_le_of_lt d.span d.timely))).mpr ⟨d.timely,d.mature⟩
  have a : ((S.sample J E t).request key).terminal=false := by
    rw [show (S.sample J E t).request key=_ from Dispatching.charge (A:=Capsule.still _) all]
    simp only [Shots.report,normal,decide_false]
  exact ⟨all,signal,(checks _ _ _ signal time a).mpr
    ⟨(k₀.slot_test J).mpr d.passed,past,(k₀.clear J d.ok).mp d.clear,
      (k₀.forward d.ok all normal ending).mp d.prediction⟩,
    (k₀.ready normal).mpr d.waited,allow⟩

end Speaker

end Dossier
end
end GSH.Mixed.Cold

