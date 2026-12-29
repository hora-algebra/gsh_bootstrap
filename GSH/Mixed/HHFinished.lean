module

public import GSH.Mixed.HHTerminal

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


theorem end_due (op : Operating J E) (d : S.Due J E (x++t) i h₀ d₀)
    (done : d₀.plan.mode=Pay.Mode.terminalV) :
    ∃ key, S₁.Due J E (x'++t') key (x'++t').length d₀ := by
  obtain ⟨rfl,through⟩ := d.1.end_eq done
  obtain ⟨key,won⟩ := a₁.terminal op d.1 done
  refine ⟨key,won,?_⟩
  intro k h v grant lt
  have ord : v.plan.mode≠Pay.Mode.terminalV := fun e =>
    Nat.ne_of_lt lt (grant.end_eq e).1
  obtain ⟨_,_,pay⟩ := a₁.symm.invoice op grant ord
  exact d.2 pay.new (final_gap a₁.left.arrived.one through pay.right)

theorem end_value (op : Operating J E) (d : S.Due J E (x++t) i h₀ d₀)
    (done : d₀.plan.mode=Pay.Mode.terminalV) (z : V) :
    S.resume J E x t z=S₁.resume J E x' t' z := by
  obtain ⟨key,e⟩ := a₁.end_due op d done
  rw [d.resumed op.laws (Nat.le_of_lt (a₁.left.later d.1)),
    e.resumed op.laws (Nat.le_of_lt (a₁.right.later e.1)),ite_eq_left done,ite_eq_left done,
    (d.1.end_eq done).1,List.length_append,List.length_append,Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left,List.take_length,List.take_length,levy,levy,a₁.prod_eq op]

theorem silence (op : Operating J E)
    (none : S.Quiet J E (x++t) ((x++t).length+1)) :
    S₁.Quiet J E (x'++t') ((x'++t').length+1) := by
  intro k h d g _
  by_cases term : d.plan.mode=Pay.Mode.terminalV
  · obtain ⟨_,won⟩ := a₁.symm.terminal op g term
    exact none won (Nat.lt_succ_self _)
  obtain ⟨_,_,pay⟩ := a₁.symm.invoice op g term
  exact none pay.new (Nat.lt_succ_of_le pay.new.positive.2)


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

