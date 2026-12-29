module

public import GSH.Mixed.RailPatch

@[expose] public section

/-! The inductive step for arbitrary later payments, including
multiple subsequent failures of the embedded history check. -/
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


namespace Joined
variable (h : Joined E S S₁ t l l' r r')
include h


theorem resume (pay : S.Granted J E t i j d₀) (ord : d₀.plan.mode≠Pay.Mode.terminalV) :
    Joined E (S.advance F t j d₀.plan) (S₁.advance F t j d₀.plan) (t.drop j) l l' r r' := by
  refine ⟨?_,h.same _ _,h.after _ _⟩
  rw [advance_first,advance_first]
  have curr : Parted F (attach S.past (t.take j++t.drop j))
      (attach S₁.past (t.take j++t.drop j)) l l' (headAt S.past) (headAt S₁.past) := by
    rw [List.take_append_drop]
    exact h.rear.endPart
  obtain ⟨a,left,right,erase₀⟩ := curr.entered d₀.plan
  have d := pay.applies_hit ord
  have e : erase (a++Journal.plain (t.drop j))=t := by
    rw [erase_add,erase₀,returns,List.take_append_drop]
  have y := h.rear.shift
  have k : Rear E (attach S.past t) (attach S₁.past t) l l' r r'
      (headAt S.past) (headAt S₁.past) := h.rear
  have z : S.position t j+r'=S₁.position t j+r := by
    unfold position point
    unfold first at y
    omega
  simp only [script,advance,attach,left,right,List.append_assoc] at d ⊢
  exact k.patch e (bounds S.past _ j).1 z d

theorem value (ok : Equipped J E) (y : V) : S.value J E t y=S₁.value J E t y := by
  induction len : t.length using Nat.strongRecOn generalizing S S₁ t y with
  | ind n ih =>
    have agree := h.coincide ok
    cases inv : S.invoice J E t with
    | none =>
      have a := uncovered inv
      rw [free_value a,free_value (agree.back.mp a),agree.close]
    | some d =>
      obtain ⟨j,b⟩ := d
      obtain ⟨i,a⟩ := invoice_ok inv
      rw [a.value,(agree.paid.mp a).value]
      split
      · rfl
      next no =>
        exact ih (t.drop j).length (by have := a.1.positive;rw [List.length_drop];omega)
          (h.resume a.1 no) _ rfl


end Joined

end Dossier
end
end GSH.Mixed.Cold

