module

public import GSH.Mixed.VRedemption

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

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}


theorem attach_again (w : Journal α M D d) (x t : Geom.Tape α M D d) :
    attach (attach w x) t=attach w (x++t) := by simp [attach]

theorem VFlow.travel
    (flow : VFlow F S x S₁ t i j) (o : Ticket p M V) (h : Nat) :
    F.Travel (attach S.past x) t 0 h o ↔ F.Travel S₁.past t 0 h o := by
  apply Parted.travel (l:=i) (l':=j)
  rw [attach_again,length_at]
  exact flow.rel

structure Resent (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d)
    (key h : Nat) (d : Bid p M V)
    (f : Residual p M V) (o : Ticket p M V) : Prop extends Saved J E S x t key h d where
  next : f.remaining=some o
  travel : F.Travel (attach S.past x) t 0 h o
  plan : Together d.plan o.plan
  price : d.amount=o.price (Tape.prod T (t.take h))

namespace Resent
variable (sent : Resent J E S x t key h d₀ f o)
include sent

theorem delivers (flow : VFlow F S x S₁ t i j) (owner : S₁.start.owner=some f) :
    J.applyFor E S₁.past S₁.start t 0 h ⟨o.plan,d₀.amount⟩ := by
  refine ⟨0,o,Dispatching.ordered_base.mpr ⟨rfl,?_⟩,(flow.travel _ _).mp sent.travel,?_⟩
  · rw [Start.ticket,owner];exact sent.next
  rw [sent.price]
  rfl

theorem closes (op : Operating J E)
    (flow : VFlow F S x S₁ t i j)
    (owner : S₁.start.owner=some f)
    (row : designated S₁.start.past=some (inkRow J E S x t key,capacity p))
    (matchFunds : S₁.aperture F t h o.plan=Transport.tape (changeAt S x S₁)
      (S.aperture F (x++t) (x.length+h) d₀.plan))
    (updated : d₀.plan.mode≠Pay.Mode.terminalV → Adjourn E S x S₁ t h d₀.plan o.plan) :
    ∀ z, S.resume J E x t z=S₁.value J E t z := by
  have cash : VFunds F S x S₁ t h d₀.plan o.plan := ⟨sent.plan,matchFunds⟩
  have paid := sent.delivers flow owner
  have ready := cash.admit sent.toSaved paid
  have due := flow.issue op.equipped sent.toSaved owner row paid sent.plan.same sent.plan.general ready
  exact sent.toSaved.transfer op due rfl cash updated

end Resent


end Dossier
end
end GSH.Mixed.Cold

