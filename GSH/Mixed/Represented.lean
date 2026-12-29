module

public import GSH.Mixed.OrbitSeat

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

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}


/-- Re-presenting a checked V owner against its entire effective bank
and the same active forecast, from either kind of incoming service. -/
theorem represented (h : ValidV U S age letter price)
    (old : S.start.owner=some (Parent p age letter price))
    (hist : z₀.history=S.start.past)
    (request : z₀.installation=some (.inl ⟨age,true,price⟩))
    (may : z₀.mode.permit z₀.order) :
    ∃ child : Pay.Owner (Content p M V),
      (z₀.command ((S.first:Int)%U.total)).install p.L S.table=some child ∧
      z₀.next ((S.first:Int)%U.total) (some child)=S.start ∧
      ∃ packet goal, child=.v packet age.val goal := by
  let x := (S.first:Int)%U.total
  obtain ⟨min,loc,life,goal,bank,adj,check,enough⟩ := h
  let packet := Register.emit Content.target (.inl (loc,letter))
  let child := Pay.Owner.v packet age.val goal
  have read : Pay.Tape.lookup p.L S.table age.val=some packet := by
    rw [Pay.Tape.lookup,ite_eq_left ⟨min,age.isLt⟩];exact bank
  have own : z₀.order.prepare p.L S.table=some child := by
    have e : z₀.order=.recallV age.val := by rw [Mandate.order,request];rfl
    have a : packet.target.adjust p.L age.val=some goal := adj
    rw [e,Pay.Order.prepare,read]
    simp only [Option.bind_eq_bind,Option.bind_some,a]
    rfl

  have seen : z₀.propose x child=some (Parent p age letter price,⟨letter.forecast,loc.shift x⟩) := by
    simp only [Mandate.propose,child,packet,Register.emit,Content.target,request,adj]
    rw [ite_eq_left (by simp)]
    rfl
  have permit : z₀.admit x child=true :=
    decide_eq_true (show z₀.allowed x child from ⟨_,_,life,seen,hist.symm ▸ check,enough⟩)
  refine ⟨child,?_,?_,packet,goal,rfl⟩
  · change (z₀.command x).install _ _=_
    simp only [Pay.Receipt.install,Mandate.command,may,ite_true,own,permit]
  change z₀.next x (some child)=_
  rw [Mandate.next]
  simp only [Option.bind_some,seen,Option.map_some,hist,←old]

end Dossier
end
end GSH.Mixed.Cold

