module

public import GSH.Mixed.VPrice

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

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}

theorem via_accept {child : Pay.Owner (Content p M V)}
    (may : (relay name row f).mode.permit (relay name row f).order)
    (found : (relay name row f).order.prepare p.L (S.aperture F t h (relay name row f))=some child)
    (valid : (relay name row f).propose (S.place t h) child=some (f,row)) :
    (S.advance F t h (relay name row f)).start.owner=some f := by
  let d := relay name row f
  have allow : d.admit (S.place t h) child=true :=
    decide_eq_true (show d.allowed (S.place t h) child from ⟨f,row,_,valid,rfl,height_budget f⟩)
  have take : S.install F t h (relay name row f)=some child := by
    unfold d at allow
    simp only [install,Pay.Receipt.install,Mandate.command,may,ite_true,found,allow]
  change ((relay name row f).next _ (S.install F t h _)).owner=_
  rw [take,Mandate.next]
  simp [valid]

theorem via_high (name : VName p) (good : explicit.row.isH)
    (ok : explicit.target.goal.explicitOK p.L) :
    (S.advance F t h (relay name explicit.row (.inl explicit))).start.owner=
      some (.inl explicit) := by
  let packet := Register.emit (Content.target (p:=p)) (.inr explicit)
  apply via_accept (child:=.h packet)
  · simp only [relay,VName.goal]
    cases name.rank <;> rfl
  · have ok' : packet.target.explicitOK p.L := ok
    change Pay.Order.prepare _ _ (.issueH packet)=_
    rw [Pay.Order.prepare,ite_eq_left ok']
  · simp only [Mandate.propose,packet,Register.emit,Content.target]
    rw [ite_eq_left ⟨good,True.intro⟩]


end Dossier
end
end GSH.Mixed.Cold

