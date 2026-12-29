module

public import GSH.Mixed.VHeldH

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


structure VPiece (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d)
    (i q r m e : Nat) (goal : Pay.Goal) (letter : RightPacket p M V)
    (row : Row p) : Prop where
  fromPost : VPath F (S.script t) r i m
  active : VPath F (S.script t) r q (m+e)
  ready : Adequate F S t r
  earlier : p.L.R≤m+e
  available : m+e<p.L.d
  paid : letter.plan.goal.adjust p.L (m+e)=some (subtract e goal)
  marked : ∃ place, F.readPost (erase (S.script t)) r=some (place,letter) ∧
    row=⟨letter.forecast,place.shift (q:Int)⟩


namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan


theorem heldV (op : Operating J E) (ph : Phase J E v S w (x++t))
    (eq : o.plan=.low π m goal) :
    ∃ r letter, π=letter.plan ∧
      VPiece F S (x++t) (S.position (x++t) slot) (S.first+headAt x)
        r m e goal letter (inkRow J E S x t key) := by
  have packed := loan.classified op ph
  have able := (loan.ticket op.safe).1
  rw [eq] at packed able
  obtain ⟨r,place,letter,seen,no,step,age₀,rfl,orig,mark⟩ := packed
  have first : VPath F (S.script (x++t)) r (S.position (x++t) slot) m :=
    ⟨⟨_,seen⟩,no,loan.start,step⟩
  have later : p.L.R≤m+e := by
    rcases loan.past with ⟨_,h₀⟩|g
    · exact Nat.le_trans (age₀ h₀) (Nat.le_add_right _ _)
    omega
  refine ⟨r,letter,rfl,first,?_,ph.low_adequate loan.drawn eq first,later,
    able.low _ _ _ rfl,able.adjust orig,_,seen,mark⟩
  rw [show S.first+headAt x=S.position (x++t) x.length from (cut _ _ _).symm]
  exact ⟨⟨_,seen⟩,no,loan.finish,by rw [Chart.step_add,step,loan.elapsed]⟩


end Bill

end Dossier
end
end GSH.Mixed.Cold

