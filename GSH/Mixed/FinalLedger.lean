module

public import GSH.Mixed.AlignedNext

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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


theorem first_result (S : RegisterState α M V D₀ b Aux g.d)
    (J : Dispatching F) (E : Ledger F)
    (t : Incidence.Program α M V D₀ b Aux g.d) (q : Nat) :
    S.Quiet J E t q ∨ (∃ i j d, S.Due J E t i j d ∧ j<q) := by
  induction q with
  | zero => exact .inl (Quiet.initial.down (Nat.zero_le _))
  | succ q ih =>
    rcases ih with h|⟨i,j,d,k,e⟩
    · rcases h.next_or_paid with u|⟨i,d,g⟩
      · exact .inl u
      exact .inr ⟨_,_,_,g,Nat.lt_succ_self _⟩
    exact .inr ⟨_,_,_,k,by omega⟩

inductive Accounted (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) :
    RegisterState α M V D₀ b Aux g.d →
    Journal α M (Record D₀ M V b Aux) g.d →
    Incidence.Program α M V D₀ b Aux g.d → Prop where
  | idle {S : RegisterState α M V D₀ b Aux g.d} {w : Journal α M (Record D₀ M V b Aux) g.d}
      {t : Incidence.Program α M V D₀ b Aux g.d} :
      S.Quiet J E t (t.length+1) → v=attach w t → Accounted J E v S w t
  | ending {S : RegisterState α M V D₀ b Aux g.d} {w : Journal α M (Record D₀ M V b Aux) g.d}
      {t : Incidence.Program α M V D₀ b Aux g.d} {i j : Nat} {d₀ : Bid p M V} :
      S.Due J E t i j d₀ → d₀.plan.mode=Pay.Mode.terminalV →
      v=attach w t → Accounted J E v S w t

  | step {S : RegisterState α M V D₀ b Aux g.d} {w : Journal α M (Record D₀ M V b Aux) g.d}
      {t : Incidence.Program α M V D₀ b Aux g.d} {i j : Nat} {d₀ : Bid p M V} :
      S.Due J E t i j d₀ → d₀.plan.mode≠Pay.Mode.terminalV →
      Accounted J E v (S.advance F t j d₀.plan) (actual w (t.take j) d₀.plan) (t.drop j) →
      Accounted J E v S w t

theorem account_for (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) :
    ∃ v, Accounted J E v S w t := by
  rcases first_result S J E t (t.length+1) with h|⟨i,j,d,k,_⟩
  · exact ⟨_,.idle h rfl⟩
  by_cases e : d.plan.mode=Pay.Mode.terminalV
  · exact ⟨_,.ending k e rfl⟩
  obtain ⟨v,a⟩ := account_for J E (S.advance F t j d.plan)
    (actual w (t.take j) d.plan) (t.drop j)
  exact ⟨v,.step k e a⟩
termination_by t.length
decreasing_by
  have := k.1.positive
  rw [List.length_drop];omega

theorem Due.busy (h : S.Due J E t i j d₀) :
    ¬S.Quiet J E t (t.length+1) := fun m => m h.1 (Nat.lt_succ_of_le h.1.positive.2)

namespace Accounted
variable {v₁ : Journal α M (Record D₀ M V b Aux) g.d}

theorem resume (a : Accounted J E v S w t) (k : S.Due J E t i j d₀)
    (e : d₀.plan.mode≠Pay.Mode.terminalV) :
    Accounted J E v (S.advance F t j d₀.plan) (actual w (t.take j) d₀.plan) (t.drop j) := by
  cases a with
  | idle h => exact (k.busy h).elim
  | ending h o =>
    obtain ⟨rfl,rfl,rfl⟩ := k.unique h
    contradiction
  | step h _ u =>
    obtain ⟨rfl,rfl,rfl⟩ := k.unique h
    exact u

theorem same (a : Accounted J E v S w t) (u : Accounted J E v₁ S w t) :
    v=v₁ := by
  induction a with
  | idle h e =>
    cases u with
    | idle _ b => exact e.trans b.symm
    | ending k | step k => exact (k.busy h).elim
  | ending k o e =>
    cases u with
    | idle h => exact (k.busy h).elim
    | ending _ _ b => exact e.trans b.symm
    | step h c =>
      obtain ⟨rfl,rfl,rfl⟩ := k.unique h
      contradiction
  | step k o _ ih => exact ih (u.resume k o)

end Accounted

end Dossier
end
end GSH.Mixed.Cold

