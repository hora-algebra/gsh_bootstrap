module

public import GSH.Mixed.VScalars

@[expose] public section

/-! A receipt through a different history. Only the common post
and appointment are fixed before the actual recipient is known. -/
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

structure VCross (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d)
    (l right t : Incidence.Program α M V D₀ b Aux g.d)
    (k q : Nat) (π : LowPlan p M V)
    (S : RegisterState α M V D₀ b Aux g.d)
    (y : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  text : erase v=l++t
  receipt : erase (S.script (y++rest v q))=right++t
  both : LowParallel F l right t k
  post : (F.line (right++t)).post (headAt right+Tape.prospect s k t)
  live : (F.line (right++t)).site (headAt right+Tape.prospect s k t)
  behind : headAt l<q
  cut : Canonical y
  before : S.first≤headAt right
  position : q+headAt right=S.first+headAt y+headAt l
  launch : Arrived J E S (y++rest v q)
  recv : Arrived J E
    (S.advance F (y++rest v q) y.length (.low π 0 π.goal)) (rest v q)

namespace VCross
variable (h₀ : VCross J E v l right t k q π S y)
include h₀

theorem late : Late F (erase v) (erase (S.script (y++rest v q)))
    (headAt l) (headAt right) := by
  rw [h₀.text,h₀.receipt];exact h₀.both.late

end VCross

theorem Posting.vCross
    (a₀ : Posting J E S x y i (q-headAt l+headAt right) j (.low π 0 π.goal) z₀' z₁)
    (laws : Laws T) (before : headAt l<q) (target : π.target=some name)
    (text : erase v=l++t) (both : LowParallel F l right t k)
    (live : (F.line (right++t)).site (headAt right+Tape.prospect s k t))
    (send : (F.line (right++t)).post (headAt right+Tape.prospect s k t))
    (old : ∃ h, h≤(x++y).length ∧ erase S.past++(x++y).take h=right ∧ (x++y).drop h=t) :
    ∃ x₀, VCross J E v l right t k q π S x₀ ∧
      S.resume J E x y z₀'=(S.advance F (x₀++rest v q) x₀.length (.low π 0 π.goal)).value
        J E (rest v q) z₁ := by
  have ordinary : (Mandate.low π 0 π.goal).mode≠Pay.Mode.terminalV := by
    simp only [LowPlan.goal,target,VName.goal]
    cases name.rank <;> simp [Mandate.mode]
  obtain ⟨c,_,u,e⟩ := a₀.ordinary laws ordinary
  obtain ⟨h,_,a,d⟩ := old
  have receipt : erase (S.script (x++y))=right++t := by
    rw [←a,←d,List.append_assoc,List.take_append_drop,script,attach,erase_add,returns]
  have early : S.first≤headAt right := by
    rw [←a,head_advance,erase_head];exact Nat.le_add_right ..
  have eq : q+headAt right=S.position (x++y) j+headAt l := by rw [a₀.place];omega
  have tail : (x++y).drop j=rest v q := by
    have z : S.first<S.position (x++y) j := by omega
    have m₀ : (erase (S.script (x++y))).drop
        (index (erase (S.script (x++y))) (S.position (x++y) j))=rest v q := by
      rw [receipt,rest,text,index_later before,index_later (by omega),
        ←List.drop_drop,List.drop_left,←List.drop_drop,List.drop_left,
        show S.position (x++y) j-headAt right=q-headAt l by omega]
    rw [script,attach,erase_add,returns,index_later (by rw [erase_head];exact z),
      ←List.drop_drop,List.drop_left,erase_head,
      position,point,Nat.add_sub_cancel_left,(gap.index_gap _ c.1).mpr c.2] at m₀
    exact m₀
  refine ⟨(x++y).take j,⟨text,?_,both,send,live,before,c.2,early,eq,?_,?_⟩,?_⟩
  · rw [←tail,List.take_append_drop,receipt]
  · rw [←tail,List.take_append_drop];exact a₀.live
  · rw [←tail,List.take_append_drop,List.length_take,Nat.min_eq_left c.1];exact u
  rw [←tail,List.take_append_drop,List.length_take,Nat.min_eq_left c.1];exact e


end Dossier
end
end GSH.Mixed.Cold

