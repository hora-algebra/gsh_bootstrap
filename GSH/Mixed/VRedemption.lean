module

public import GSH.Mixed.VFunds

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


theorem VFunds.admit (cash : VFunds F S x S₁ t h d₀.plan d₁.plan)
    (old : Saved J E S x t key h d₀)
    (paid : J.applyFor E S₁.past S₁.start t 0 h d₁) :
    S₁.admitted F t h d₁.plan := by
  have both (ord : d₀.plan.mode≠Pay.Mode.terminalV) :
      0<S.span F (x++t) (x.length+h) ∧ 0<S₁.span F t h := by
    obtain ⟨i,w,d,tr,rfl⟩ := paid
    obtain ⟨rfl,_⟩ := Dispatching.ordered_base.mp d
    exact ⟨old.won.1.span_positive ord,span_pos tr.1
      ((tr.ord (cash.same.same ▸ ord)).2.2.1)⟩
  rw [admitted,cash.agree,←cash.same.same,Transport.mode,←same_ready both]
  exact old.won.1.allowed

def Adjourn (E : Ledger F) (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d) (S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (h : Nat)
    (c d : Mandate p M V) :=
  let u := S.advance F (x++t) (x.length+h) c
  let v := S₁.advance F t h d
  ∃ i j k l, Rear E (u.script (t.drop h)) (v.script (t.drop h)) i j k l u.first v.first

namespace Saved
variable (old : Saved J E S x t key h d₀)
include old

theorem transfer (op : Operating J E)
    (now : S₁.Due J E t 0 h d₁)
    (amount : d₀.amount=d₁.amount)
    (cash : VFunds F S x S₁ t h d₀.plan d₁.plan)
    (updated : d₀.plan.mode≠Pay.Mode.terminalV → Adjourn E S x S₁ t h d₀.plan d₁.plan) :
    ∀ z, S.resume J E x t z=S₁.value J E t z := by
  intro z
  rw [old.won.resumed op.laws (Nat.le_add_right ..),now.value,
    Nat.add_sub_cancel_left,amount,←cash.same.same]
  split
  · rfl
  next ord =>
    obtain ⟨i,j,k,l,ok⟩ := updated ord
    have a : Joined E (S.advance F (x++t) (x.length+h) d₀.plan)
        (S₁.advance F t h d₁.plan) (t.drop h) i j k l := ⟨ok,cash.renew,cash.roll⟩
    rw [List.drop_append,List.drop_eq_nil_of_le (Nat.le_add_right x.length h),List.nil_append,
      Nat.add_sub_cancel_left]
    exact a.value op.equipped _

end Saved


end Dossier
end
end GSH.Mixed.Cold

