module

public import GSH.Mixed.HHLate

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


theorem heat (setup : HHSetup J E Θ)
    (a : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀)
    (long : block (F.changed (S.script (x++t))) q+E.radius+10000<
      block (F.changed (S.script (x++t))) (S.position (x++t) h₀)) :
    Rear E ((S.advance F (x++t) h₀ d₀.plan).script ((x++t).drop h₀))
      ((S₁.advance F (x'++t') h₁ d₀.plan).script ((x'++t').drop h₁)) l l' r r'
      (S.position (x++t) h₀) (S₁.position (x'++t') h₁) := by
  have pos := a.old.applies_hit a.ordinary
  by_cases gen : d₀.plan.aim.general
  · have far := a₁.stretch a gen
    rw [←advance_full (S:=S) (F:=F) (j:=h₀) (z₀:=d₀.plan)] at far
    exact (a₁.shifted a gen).heated setup.op.size.long setup.op.weak far pos (a₁.locates a)
  rw [kept _ _ _ _ gen] at pos
  rw [kept _ _ _ _ gen,kept _ _ _ _ gen]
  have z := a₁.seam.horizon
  have low : q≤r := Nat.le_trans (Nat.le_of_lt ((F.changed _).next_adv _)) z.later
  exact z.part.heat z.oldPending low pos (a₁.locates a)
    (by have := z.early;omega) (by have := setup.radius;omega)

theorem late (setup : HHSetup J E Θ)
    (a : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀)
    (long : block (F.changed (S.script (x++t))) q+E.radius+10000<
      block (F.changed (S.script (x++t))) (S.position (x++t) h₀))
    (z : V) :
    (S.advance F (x++t) h₀ d₀.plan).value J E ((x++t).drop h₀) z=
    (S₁.advance F (x'++t') h₁ d₀.plan).value J E ((x'++t').drop h₁) z := by
  let u := S.advance F (x++t) h₀ d₀.plan
  let v := S₁.advance F (x'++t') h₁ d₀.plan
  have z₀ := a₁.seam.horizon.part
  have rear := a₁.heat setup a long
  have pos : l<S.position (x++t) h₀ := by
    have := z₀.wide
    have := (F.measured _ z₀.ok).pos
    have := rear.early
    omega
  have later := residual z₀.suffix a₁.left.arrived.canonical a₁.right.arrived.canonical
    a.left a.right (z₀.map (a₁.locates a)) pos
  have together : Joined E u v ((x'++t').drop h₁) l l' r r' := by
    have amount : u.shift v=((j':Int)-j) := by
      unfold shift u v
      rw [advance_first,advance_first]
      have := a.purse.time
      omega
    refine ⟨?_,a.purse.renewed _,?_⟩
    · unfold u v
      rw [advance_first,advance_first]
      rwa [later] at rear
    rw [amount]
    exact a.purse.table _
  rw [later]
  exact together.value setup.op.equipped _


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

