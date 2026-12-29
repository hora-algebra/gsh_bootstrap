module

public import GSH.Mixed.HHTell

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


namespace HHRun
variable (a₁ : HHRun J E S x t q)
include a₁


theorem terminal_slot (won : S.Granted J E (x++t) i (x++t).length d₀)
    (done : d₀.plan.mode=Pay.Mode.terminalV)
    (e : Speaker E S (x++t) i role k k') :
    role=.slot ∧
    block (F.changed (S.script (x++t))) q+10000 <
      block (F.changed (S.script (x++t))) k := by
  obtain ⟨high,late⟩ := (e.finalTime won.valid won.applied a₁.arrived.one
    (won.end_eq done).2 done).mp won.checks.toTimely
  have step := a₁.margin
  have have₀ : block (F.changed (S.script (x++t))) q+10000 <
      block (F.changed (S.script (x++t))) k := by omega
  refine ⟨?_,have₀⟩
  cases role with
  | slot => rfl
  | visit =>
    have := E.times.room
    have := high rfl
    omega
  | old =>
    have exact_slot : k=S.first := by
      rw [←e.at_index,e.old_iff.mp rfl]
      exact Journal.start ..
    rw [exact_slot] at late
    have low : block (F.changed (S.script (x++t))) S.first≤
      block (F.changed (S.script (x++t))) (S.held x) :=
      Line.label_mono _ (Nat.le_add_right _ _)
    have := a₁.soon
    omega

theorem charged (op : Operating J E)
    (won : S.Granted J E (x++t) i (x++t).length d₀)
    (done : d₀.plan.mode=Pay.Mode.terminalV) :
    ∃ k key o, FirstGap (x++t) k ∧
      block (F.changed (S.script (x++t))) q + 10000 <
        block (F.changed (S.script (x++t))) key ∧
      SignOff J E (S.script (x++t)) S.start S.first key (S.position (x++t) k) o ∧
      d₀=Almanac.payoff (T:=T) (x++t) k (x++t).length o := by
  obtain ⟨role,key,_,e⟩ := receives_key won.signal
  obtain ⟨rfl,high⟩ := a₁.terminal_slot won done e
  obtain ⟨k,o,g,d,price⟩ := e.tell op.typed a₁.arrived.one won done
  exact ⟨k,key,o,g,high,d,price⟩


end HHRun

end Dossier
end
end GSH.Mixed.Cold

