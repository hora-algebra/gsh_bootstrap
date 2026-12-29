module

public import GSH.Mixed.HHEarn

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


structure HHAward (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (t' : Incidence.Program α M V D₀ b Aux g.d)
    (q q' j j' i i' h₀ h₁ : Nat) (d : Bid p M V) : Prop where
  old : S.Granted J E t i h₀ d
  new : S₁.Granted J E t' i' h₁ d
  ordinary : d.plan.mode≠Pay.Mode.terminalV
  left : FirstGap t h₀
  right : FirstGap t' h₁
  link : PairAt q q' j j' (S.position t h₀) (S₁.position t' h₁)
  purse : Purse F S S₁ t t' h₀ h₁ ((j':Int)-j)


namespace HHJoint
variable (a₁ : HHJoint J E S x t S₁ x' t' q q' j j' l l' r r')
include a₁


theorem invoice (op : Operating J E)
    (d : S.Granted J E (x++t) i h₀ d₀) (plain : d₀.plan.mode≠Pay.Mode.terminalV) :
    ∃ i' h₁, HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀ := by
  obtain ⟨role,opening,c,k,o,b,_,e,order,price⟩ := d.hears op.typed
    a₁.left.arrived.canonical plain
  have plan : d₀.plan=o.plan := by rw [price];rfl
  have life : (Notice.sender E (S.script (x++t)) S.start role opening).life≤capacity p := by
    have v := d.width
    rw [b.exact J] at v
    exact v
  have young (u : S.position (x++t) h₀<r) :
      Attend (F.changed (S.script (x++t))) (S.position (x++t) h₀) := by
    have cap := a₁.seam.horizon.early
    have low : block (F.changed (S.script (x++t))) (S.position (x++t) h₀)≤
        block (F.changed (S.script (x++t))) r := Line.label_mono _ (Nat.le_of_lt u)
    exact a₁.left.scheduled d e order plan (by omega)
  obtain ⟨i₁,c₁,k₁,target,o₁,pair,new,paid⟩ := a₁.seam.hearing op.laws op.equipped
    a₁.record a₁.past order (a₁.left.after d e) (Cold.Pending.clear _ _)
    (a₁.left.recent d e plain b) life (a₁.left.flight d e order plan) young
  have lt := (a₁.pair.lt pair).mp (a₁.left.past d e)
  have lo : S₁.first≤target := by unfold held at lt;omega
  have hi := (pair.le a₁.seam.finish).mp (bounds _ _ _).2
  obtain ⟨here,z⟩ := receives (w:=S₁.past) (t:=x'++t') lo hi
  change S₁.position (x'++t') _=target at z
  rw [←z] at pair new paid
  have cash := a₁.earn pair (a₁.left.past d e) young
  have price' := price.trans paid
  have val : S₁.admitted F (x'++t') (localAt S₁.past (x'++t') target) o₁.plan := by
    have ok := (cash.ready d₀.plan).mp d.allowed
    rw [price'] at ok
    exact ok
  obtain ⟨key,won⟩ := honored op.typed a₁.right.arrived.canonical here new val
  rw [←price'] at won
  exact ⟨key,_,d,won,plain,e,here,pair,cash⟩


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

