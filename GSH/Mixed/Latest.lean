module

public import GSH.Mixed.ActualPaid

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


theorem Enrolled.pending (h : Enrolled J E S w t) :
    ∃ r, r≤S.first ∧ (r=0 ∨ Paid w r ∧ Paid S.past r) ∧ Cold.Pending S.past r ∧
      Cold.Pending w r := by
  induction h with
  | start => exact ⟨0,Nat.le_refl _,Or.inl rfl,
      fun _ e p => Nat.not_le_of_lt e p.bounds.2,fun _ e p => Nat.not_le_of_lt e p.bounds.2⟩
  | @paid S w t i j d b k o ih =>
    have l := b.held.length
    have e := k.1.ordinary o
    cases g : d.plan.aim.general with
    | true =>
      refine ⟨S.position t j,?_,.inr ⟨?_,?_⟩,?_,?_⟩
      · rw [advance_first];exact Nat.le_refl _
      · rw [actual_paid e.1.2 (k.1.grows o),l]
        exact .inr ⟨rfl,g⟩
      · rw [advance,Mandate.entered,ite_eq_left g]
        exact Almanac.paid_rebuild _ e.1.2 (k.1.grows o)
      · intro u late p
        have f : u≤(S.advance F t j d.plan).first := p.bounds.2
        rw [advance_first] at f
        omega
      intro u late p
      have le := p.bounds.2
      rw [actual_head,l] at le
      exact (Nat.not_le_of_gt late) le

    | false =>
      obtain ⟨r,b,h,n,m⟩ := ih
      refine ⟨r,?_,?_,?_,?_⟩
      · rw [advance_first];exact Nat.le_trans b (Nat.le_of_lt e.2.1)
      · simp only [advance,Mandate.entered,actual,g,ite_false,Bool.false_eq_true,attach,full]
        exact h
      · intro u z
        simp only [advance,Mandate.entered,g,ite_false,Bool.false_eq_true,attach,full]
        exact n _ z
      · intro u z
        simp only [actual,g,ite_false,Bool.false_eq_true,attach,full]
        exact m _ z

theorem Located.last_marker (h : Located J E v q S w x) :
    let u := S.script (x++rest v q)
    ∃ r, r≤q ∧ (r=0 ∨ Paid v r ∧ Paid u r) ∧ Cold.Pending u r ∧
      (∀ j, r<j → j≤q → ¬Paid v j) := by
  obtain ⟨r,a,k,n,m⟩ := h.phase.previous.pending
  refine ⟨r,Nat.le_trans a h.after,?_,?_,?_⟩
  · rw [script,attach,full,h.phase.later.marked_before (by rw [h.phase.held.length];exact a)]
    exact k
  · intro j l
    rw [script,attach,full]
    exact n _ l

  · intro j l u
    rw [h.phase.later.marked_through h.phase.held h.waiting.quiet (by rw [h.stamp];exact u)]
    exact m _ l


end Dossier
end
end GSH.Mixed.Cold

