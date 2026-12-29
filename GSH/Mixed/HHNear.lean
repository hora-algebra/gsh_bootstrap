module

public import GSH.Mixed.HHReturn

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


theorem near (setup : HHSetup J E Θ)
    (a : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀)
    (d : S.Due J E (x++t) i h₀ d₀)
    (e : S₁.Due J E (x'++t') i' h₁ d₀)
    (young : block (F.changed (S.script (x++t))) (S.position (x++t) h₀)≤
      block (F.changed (S.script (x++t))) q+E.radius+10000) :
    HHJoint J E (S.advance F (x++t) h₀ d₀.plan) [] ((x++t).drop h₀)
      (S₁.advance F (x'++t') h₁ d₀.plan) [] ((x'++t').drop h₁) q q' j j' l l' r r' := by
  have neg := a₁.earlyHit a (by have := setup.op.weak;omega)
  have one := a₁.left.restarted setup d a.ordinary young neg
  have two := a₁.right.restarted setup e a.ordinary
    (by have := a₁.seam.blocks a.link;omega) neg
  have next : q<(S.advance F (x++t) h₀ d₀.plan).first := by
    rw [advance_first]
    exact a₁.left.after a.old a.left
  have pair : PairAt q q' j j' (S.advance F (x++t) h₀ d₀.plan).first
      (S₁.advance F (x'++t') h₁ d₀.plan).first := by
    rw [advance_first,advance_first]
    exact a.link
  refine ⟨one,two,?_,pair,.inr ⟨next,pair,a.purse.renewed _⟩,
    fun bad => False.elim (Nat.not_le_of_gt next bad),?_⟩
  · rw [List.nil_append,List.nil_append,kept _ _ _ _ neg,kept _ _ _ _ neg]
    exact a₁.seam
  have left := a.old.applies_hit a.ordinary
  have right := a.new.applies_hit a.ordinary
  rw [←advance_first (z₀:=d₀.plan) (F:=F)] at left right
  rw [List.nil_append,List.nil_append,List.length_nil,uncut_base left,uncut_base right,
    a.purse.table]
  exact fun _ _ => rfl


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

