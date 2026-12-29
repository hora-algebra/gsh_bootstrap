module

public import GSH.Mixed.References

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


theorem Phase.hit_before (h : Phase J E v S w t) (a : S.Due J E t i j d₀)
    (old : Paid v q) (prior : q<S.position t j) : q≤S.first := by
  by_cases f : d₀.plan.mode=Pay.Mode.terminalV
  · have no : ¬(∃ i j d, S.Due J E t i j d ∧ d.plan.mode≠Pay.Mode.terminalV) := by
      rintro ⟨_,_,_,k,r⟩
      obtain ⟨rfl,rfl,rfl⟩ := a.unique k
      contradiction
    have u : v=attach w t := by
      cases h.later with
      | step k r => exact (no ⟨_,_,_,k,r⟩).elim
      | idle _ e | ending _ _ e => exact e
    rw [u,attach,full] at old
    exact Nat.le_trans old.bounds.2 (Nat.le_of_eq h.held.length)
  have e : headAt w+headAt (t.take j)=S.position t j := by rw [h.held.length];rfl
  rw [(h.later.resume a f).marked_before (by rw [actual_head,e];omega),
    actual_paid (a.1.ordinary f).1.2 (a.1.grows f),e] at old
  have l := old.resolve_right (fun l => (Nat.ne_of_lt prior) l.1)
  exact Nat.le_trans l.bounds.2 (Nat.le_of_eq h.held.length)

def Occurs (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat) :=
  ∃ S w t i j d, Phase J E v S w t ∧ S.Due J E t i j d ∧ d.plan.aim.general ∧ S.position t j=q

theorem Accounted.marked (h : Accounted J E v S w t) (start : Enrolled J E S w t)
    (yes : Paid v q) (after : S.first<q) : Occurs J E v q := by
  induction h with
  | idle _ e | ending _ _ e =>
    rw [e,attach,full] at yes
    exact False.elim ((Nat.not_le_of_gt after)
      (Nat.le_trans yes.bounds.2 (Nat.le_of_eq start.held.length)))
  | @step S w t i j d e o k ih =>
    by_cases n : S.position t j<q
    · apply ih (.paid start e o)
      rwa [advance_first]
    have l := Accounted.step e o k
    have p : Phase J E v S w t := ⟨start,l⟩
    have a : S.position t j=q :=
      Nat.le_antisymm (Nat.le_of_not_gt fun b => (Nat.not_le_of_gt after) (p.hit_before e yes b))
        (Nat.le_of_not_gt n)
    have gen : d.plan.aim.general := (l.marked_hit start.held e o).mp (a ▸ yes)
    exact ⟨_,_,_,_,_,_,p,e,gen,a⟩

theorem Entire.paid (h : Entire J E v) (yes : Paid v q) : Occurs J E v q :=
  h.later.marked h.previous yes yes.bounds.1

theorem Occurs.arrival (h : Occurs J E v q) : Attend (F.changed v) q := by
  obtain ⟨_,_,_,_,_,_,u,l,b,rfl⟩ := h
  exact u.actual_visit l (l.1.real_target b)

theorem Occurs.spaced (h : Occurs J E v q) (k : Reserves J)
    (old : r=0 ∨ Paid v r) (before : r<q) :
    block (F.changed v) r+p.L.k<block (F.changed v) q := by
  obtain ⟨_,_,_,_,_,_,u,l,b,rfl⟩ := h
  have low := u.general_age l b k
  have f : r≤_ := old.elim (fun z => z ▸ Nat.zero_le _)
    (fun e => u.hit_before l e before)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
    ((F.changed v).label_mono (Nat.le_trans f (Nat.le_add_right _ _))) _) low


end Dossier
end
end GSH.Mixed.Cold

