module

public import GSH.Mixed.HHOldSign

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


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
  (claim : StoredClaim J E w q x₀ u e₀ i c₀ k o)
  (other : StoredClaim J E v q' x₁ u' e₀ i' c₁ k' o')
include h claim other


theorem priorHearing (ok : Equipped J E)
    (earlier : Hearing J E w u x₀ e₀.role i c₀ k h₀ o) (after : q<h₀)
    (advance : ∀ n m, o.plan.aim.target=.general n m →
      q<(F.changed w).chart.step k n) :
    ∃ h₁, PairAt q q' j j' h₀ h₁ ∧
        Hearing J E v u' x₁ e₀.role i' c₁ k' h₁ o' := by
  have terms := equalPlan claim other
  have eq : block (F.changed w) q+block (F.changed v) k'=
      block (F.changed v) q'+block (F.changed w) k := by
    have := claim.counting.2.1;have := other.counting.2.1
    omega
  obtain ⟨h₁,dest,e,ge,_⟩ := h.horizon.move (h.horizon.sight h.suffix h.distant)
    claim.counting.1 other.counting.1 claim.before other.before eq earlier.target after advance
  have last := h.step ge e
  have time := h.blocks last
  have hi := (last.later after).1
  have start := claim.origin.2.1
  have endAt := other.origin.2.1
  refine ⟨h₁,last,h.horizon.new.ok,other.past,other.issued,other.origin.1,
    other.early,other.span,?_,?_,other.counting.1,?_,
    earlier.waited.imp id (by omega),fun vis => by have := earlier.mature vis;omega,
    other.passed,other.clear,?_⟩
  · rcases other.time with a|a <;> omega
  · rw [←terms];exact earlier.regular
  · rwa [←terms]
  rw [←terms]
  exact h.priorForward claim other ok last earlier.prediction

end HHSeam
end
end GSH.Mixed.Cold
