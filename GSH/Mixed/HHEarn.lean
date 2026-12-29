module

public import GSH.Mixed.HHFacts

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


namespace HHJoint
variable (a₁ : HHJoint J E S x t S₁ x' t' q q' j j' l l' r r')
include a₁


theorem stamp : PairAt q q' j j'
    (S.position (x++t) x.length) (S₁.position (x'++t') x'.length) := by
  rw [at_held,at_held]
  exact a₁.pair

theorem earn (pair : PairAt q q' j j'
      (S.position (x++t) h₀) (S₁.position (x'++t') h₁))
    (later : S.held x<S.position (x++t) h₀)
    (hit : S.position (x++t) h₀<r →
      Attend (F.changed (S.script (x++t))) (S.position (x++t) h₀)) :
    Purse F S S₁ (x++t) (x'++t') h₀ h₁ ((j':Int)-j) := by
  have start := a₁.pair.left
  have after := pair.later (Nat.lt_of_le_of_lt start later)
  have low : S.first<S.position (x++t) h₀ := by unfold held at later;omega
  have low' : S₁.first<S₁.position (x'++t') h₁ := by
    have u := (a₁.pair.lt pair).mp later
    unfold held at u
    omega
  have news : (F.changed (S.script (x++t))).next q≤S.position (x++t) h₀ := by
    rcases Nat.lt_or_ge (S.position (x++t) h₀) r with young|old
    · exact a₁.seam.horizon.old.here.separated (hit young) (by omega)
    exact Nat.le_trans a₁.seam.horizon.later old
  refine ⟨by omega,⟨span_pos a₁.seam.horizon.old.ok low,span_pos a₁.seam.horizon.new.ok low'⟩,?_⟩
  exact a₁.seam.funds rfl rfl a₁.stamp pair (by rw [at_held];exact a₁.left.here)
    (by rw [at_held];exact later) news a₁.cache


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

