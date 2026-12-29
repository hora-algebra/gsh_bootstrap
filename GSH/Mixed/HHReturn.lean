module

public import GSH.Mixed.HHWhole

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

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index₀ : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}

variable {P : Line} {m₂ m₃ : Nat} {z₀' : Mandate p M V}
    {C₀ C₁ : Pay.Tape (Content p M V)}
    {y₀ y₁ : Content p M V}

variable {d₁ : Bid p M V} {role' : Control.Role} {i₂ k₂ : Nat}

namespace Dossier


theorem Arrived.renewed (e : Arrived J E S t) (setup : HHSetup J E Θ)
    (after : q≤S.first) : S.FreeWindow J E t q (p.hist+11999) := by
  intro a b d won gen _ short
  obtain ⟨k,o,m,n,draw,goal,lo,_⟩ := won.plan_time gen
  have age := e.order setup.op.safe draw m n goal
  rw [beat_read E e.valid k] at lo
  have before : block (F.changed (S.script t)) q≤
      block (F.changed (S.script t)) (S.position t k) :=
    Line.label_mono _ (Nat.le_trans after (bounds _ _ _).1)
  have := setup.buffer
  have := setup.safe
  omega

theorem Arrived.first_live (e : Arrived J E S t) (neq : 0<S.first) :
    Attend (F.changed (S.script t)) S.first := by
  cases e with
  | start => exact (Nat.lt_irrefl _ neq).elim
  | paid _ a b =>
    rw [advance_first]
    exact a.1.applies_hit b


namespace HHRun
variable (a₁ : HHRun J E S x t q)
include a₁


theorem restarted (setup : HHSetup J E Θ)
    (k : S.Due J E (x++t) i h₀ d₀) (plain : d₀.plan.mode≠Pay.Mode.terminalV)
    (short : block (F.changed (S.script (x++t))) (S.position (x++t) h₀)≤
      block (F.changed (S.script (x++t))) q + E.radius + 10000)
    (local₀ : ¬d₀.plan.aim.general) :
    HHRun J E (S.advance F (x++t) h₀ d₀.plan) [] ((x++t).drop h₀) q := by
  have next := a₁.arrived.paid k plain
  have ready : q≤(S.advance F (x++t) h₀ d₀.plan).first := by
    rw [advance_first]
    exact Nat.le_of_lt (a₁.after k.1 (k.1.ordinary plain).1)
  refine ⟨next,.inl rfl,?_,?_,?_,next.renewed setup ready,?_,?_⟩
  · simpa [held,headAt,letters] using ready
  · simp only [List.nil_append,held,headAt,letters,advance_first]
    exact k.1.applies_hit plain
  · intro _ _ _ d l
    exact Nat.not_lt_of_ge d.positive.1 l
  · simp only [List.nil_append,held,headAt,letters,advance_first,
      kept _ _ _ _ local₀]
    exact short
  · rw [List.nil_append,kept _ _ _ _ local₀]
    exact a₁.margin


end HHRun

end Dossier
end
end GSH.Mixed.Cold

