module

public import GSH.Mixed.HHTransfer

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


theorem final_payoff (e : t.drop k=t'.drop k') (o : Ticket p M V) :
    Almanac.payoff (T:=T) t k t.length o=Almanac.payoff (T:=T) t' k' t'.length o := by
  change (⟨o.plan,o.price (prod T ((t.take t.length).drop k))⟩ : Bid p M V)=
    ⟨o.plan,o.price (prod T ((t'.take t'.length).drop k'))⟩
  rw [List.take_length,List.take_length,e]


namespace HHJoint
variable (a₁ : HHJoint J E S x t S₁ x' t' q q' j j' l l' r r')
include a₁


theorem terminal (op : Operating J E)
    (won : S.Granted J E (x++t) i h₀ d₀)
    (done : d₀.plan.mode=Pay.Mode.terminalV) :
    ∃ key, S₁.Granted J E (x'++t') key (x'++t').length d₀ := by
  obtain ⟨rfl,through⟩ := won.end_eq done
  obtain ⟨k,b,g,gap,after,order,paid⟩ := a₁.left.charged op won done
  have h := a₁.seam.horizon.part
  have late : r≤b := by
    apply Nat.le_of_not_gt
    intro bad
    have e : block (F.changed (S.script (x++t))) b≤block (F.changed (S.script (x++t))) r :=
      Line.label_mono _ (Nat.le_of_lt bad)
    have := a₁.seam.horizon.early
    omega
  obtain ⟨i',k',link,other⟩ := a₁.seam.transfer op.equipped a₁.record late order
  obtain ⟨cut,w⟩ := receives (w:=S₁.past) (t:=x'++t')
    (Nat.le_trans other.past other.early) other.bound
  change S₁.position (x'++t') _=k' at w
  rw [←w] at other link
  have dist : l<S.position (x++t) k := by
    have := h.wide
    have := (F.measured _ h.ok).pos
    have := order.early
    omega
  have same := residual h.suffix a₁.left.arrived.canonical a₁.right.arrived.canonical
    gap cut (h.map link) dist
  rw [paid,final_payoff same]
  exact other.accept op.typed a₁.right.arrived.one (a₁.closed.mp through) cut


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

