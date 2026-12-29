module

public import GSH.Mixed.VGiveH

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

theorem via_low (rank : name.rank=none)
    (visible : p.L.R≤age.val) (paid : letter.plan.goal.adjust p.L age.val=some goal)
    (roweq : row=⟨letter.forecast,place.shift (S.place t h)⟩)
    (seen : S.aperture F t h (relay name row (Parent p age letter price)) age.val=
      some (Register.emit Content.target (.inl (place,letter)))) :
    (S.advance F t h (relay name row (Parent p age letter price))).start.owner=
      some (Parent p age letter price) := by
  let packet := Register.emit Content.target (.inl (place,letter))
  have read : Pay.Tape.lookup p.L (S.aperture F t h (relay name row (Parent p age letter price)))
      age.val=some packet := by
    rw [Pay.Tape.lookup,ite_eq_left ⟨visible,age.isLt⟩];exact seen
  apply via_accept (child:=.v packet age.val goal)
  · simp only [relay,VName.goal,rank]
    rfl
  · have a : packet.target.adjust p.L age.val=some goal := paid
    change Pay.Order.prepare _ _ (.recallV age.val)=_
    rw [Pay.Order.prepare,read]
    simp only [Option.bind_eq_bind,Option.bind_some,a]
  · subst row
    simp only [Mandate.propose,packet,Register.emit,Content.target,relay,via,
      Parent,requested,Mandate.installation,paid]
    rw [ite_eq_left (by simp)]
    

end Dossier
end
end GSH.Mixed.Cold

