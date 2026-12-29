module

public import GSH.Mixed.VScript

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


namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan


theorem general_after (op : Operating J E) (gen : o.plan.aim.general)
    (flow : VFlow F S x S₁ t i j) :
    Adjourn E S x S₁ t h d₀.plan (reduced e o.plan) := by
  obtain ⟨u,a,b,text⟩ := loan.history_shift op gen flow
  have part : Parted F (attach (attach S.past x) t) (attach S₁.past t) i j
      (headAt (attach S.past x)) (headAt S₁.past) := by
    rw [attach_again,length_at];exact flow.rel
  have merge : erase (u++Journal.plain (t.drop h))=t := by
    rw [erase_add,text,returns,List.take_append_drop]
  have now : Parted F
      ((S.advance F (x++t) (x.length+h) d₀.plan).script (t.drop h))
      ((S₁.advance F t h (reduced e o.plan)).script (t.drop h)) i j
      (S.first+headAt x) S₁.first := by
    have res := part.right _ merge
    rw [length_at] at res
    simp only [script,attach,a,b,List.append_assoc]
    simpa only [attach,first,List.append_assoc] using res
  have ord : d₀.plan.mode≠Pay.Mode.terminalV :=
    loan.won.1.real_target (loan.plan.symm ▸ gen)
  have eq := loan.won.1.applies_hit ord
  rw [←List.drop_drop,List.drop_left] at eq
  have bound := loan.scope_after op gen
  have margin : erase ((S.advance F (x++t) (x.length+h) d₀.plan).script (t.drop h))=
      erase (S.script (x++t)) := by
    simpa only [←List.drop_drop,List.drop_left] using
      (advance_full (S:=S) (F:=F) (t:=x++t) (j:=x.length+h) (z₀:=d₀.plan))
  dsimp only [Adjourn]
  rw [advance_first,advance_first]
  rw [←margin] at bound
  exact ⟨_,_,_,_,now.heated op.size.long op.weak bound eq (VFlow.pos h)⟩


end Bill

end Dossier
end
end GSH.Mixed.Cold

