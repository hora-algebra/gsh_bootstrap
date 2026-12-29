module

public import GSH.Mixed.HHInvoice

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


theorem obey (op : Operating J E)
    (h : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀)
    (k : S.Due J E (x++t) i h₀ d₀) :
    S₁.Due J E (x'++t') i' h₁ d₀ := by
  refine ⟨h.new,?_⟩
  intro a b d g lt
  have plain : d.plan.mode≠Pay.Mode.terminalV := by
    intro y
    have := (g.end_eq y).1
    have := h.new.positive.2
    omega
  obtain ⟨_,_,b⟩ := a₁.symm.invoice op g plain
  have e := (b.link.lt h.link.symm).mp (Journal.point_strict S₁.past h.right lt)
  exact k.2 b.new (Nat.lt_of_not_ge fun w => Nat.not_le_of_gt e (point_order _ _ w))

theorem due (op : Operating J E) (k : S.Due J E (x++t) i h₀ d₀)
    (moved : d₀.plan.mode≠Pay.Mode.terminalV) :
    ∃ i' h₁, HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀ ∧
      S₁.Due J E (x'++t') i' h₁ d₀ := by
  obtain ⟨i',h₁,h⟩ := a₁.invoice op k.1 moved
  exact ⟨i',h₁,h,a₁.obey op h k⟩

theorem earlyHit (h : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀)
    (bound : block (F.changed (S.script (x++t))) (S.position (x++t) h₀)≤
      block (F.changed (S.script (x++t))) q+p.hist+11999) :
    ¬d₀.plan.aim.general := by
  intro gen
  have := a₁.left.far h.old h.left gen
  omega

theorem earlySeat (h : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀)
    (young : S.position (x++t) h₀<r) :
    Attend (F.changed (S.script (x++t))) (S.position (x++t) h₀) := by
  have e : block (F.changed (S.script (x++t))) (S.position (x++t) h₀)≤
    block (F.changed (S.script (x++t))) r :=
    Line.label_mono _ (Nat.le_of_lt young)
  have y := a₁.seam.horizon.early
  obtain ⟨_,_,_,_,seat,go⟩ := h.old.motion h.ordinary
  exact go.ordinary seat (Bool.eq_false_iff.mpr (a₁.earlyHit h (by omega)))


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

