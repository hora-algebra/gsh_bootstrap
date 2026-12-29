module

public import GSH.Mixed.SpeakerRelease

@[expose] public section

/-! Read an actual nonterminal payment in the absolute coordinates of its journal. -/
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


theorem early (draw : (J.pages E S.past S.start).draw t key k=some o) :
    i≤S.position t k := by
  rw [←k₀.at_index]
  apply point_order
  cases key with
  | zero => exact Nat.zero_le _
  | succ l => rw [Nat.add_sub_cancel]; exact (Dispatching.ordered_slot.mp draw).2.2.2.1

theorem success (typed : Archive.Typed E) (won : S.Granted J E t key h d₀)
    (plain : d₀.plan.mode≠Pay.Mode.terminalV) :
    ∃ k o, FirstGap t k ∧ FirstGap t h ∧
      Hearing J E (S.script t) S.start S.first role i j (S.position t k) (S.position t h) o ∧
      d₀=Almanac.payoff (T:=T) t k h o := by
  obtain ⟨ending,positive,_⟩ := won.ordinary plain
  have time := won.checks.toTimely
  have a : ((S.sample J E t).request key).terminal=false := by
    rw [show (S.sample J E t).request key=_ from Dispatching.charge (A:=Capsule.still _) won.applied]
    simp only [Shots.report,plain,decide_false]
  obtain ⟨pass,back,clear,forward⟩ := (checks _ _ _ won.signal time a).mp won.checks
  obtain ⟨last,mature⟩ := (k₀.punctual won.valid won.applied plain ending positive).mp time
  have view := (k₀.forward won.valid won.applied plain ending).mpr forward
  have ready := (k₀.ready plain).mp won.waited
  obtain ⟨k,o,d,u,rfl⟩ := won.applied
  have before := k₀.early d
  have g₀ := u.2.2.1
  have normal := u.ord plain
  exact ⟨k,o,g₀,ending,⟨won.valid,k₀.left.1,
    (k₀.checks_before typed won.valid g₀ before).mpr ⟨d,back⟩,
    (k₀.shown J).mp won.signal,before,k₀.left.2.1,last,u.2.1,normal.2.1,normal.2.2,
    ready,mature,(k₀.slot_test J).mp pass,(k₀.clear J won.valid).mpr clear,view⟩,rfl⟩

end Speaker

end Dossier
end
end GSH.Mixed.Cold

