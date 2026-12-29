module

public import GSH.Mixed.Polling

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


def Quiet (S : RegisterState α M V D₀ b Aux g.d) (J : Dispatching F)
    (E : Ledger F) (t : Incidence.Program α M V D₀ b Aux g.d) (q : Nat) :=
  ∀ ⦃i j d⦄, S.Granted J E t i j d → j<q → False

def Pending (S : RegisterState α M V D₀ b Aux g.d) (J : Dispatching F)
    (E : Ledger F) (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :=
  S.Quiet J E t i ∧
  ((S.poll J E t).role i=.visit →
    ∀ ⦃k l d⦄, S.Granted J E t k l d → k<i → d.plan.aim.general →
      E.beat S.past t l=(S.poll J E t).start i → False)

def Due (S : RegisterState α M V D₀ b Aux g.d) (J : Dispatching F)
    (E : Ledger F) (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat)
    (d : Bid p M V) := S.Granted J E t i j d ∧ S.Quiet J E t j

variable {l : Nat} {d₁ : Bid p M V}

theorem quiet_iff (cover : Covered J E A) (one : One t) :
    (J.press E A phi).agenda.Quiet (S.written A) t q ↔ S.Quiet J E t q := by
  constructor
  · intro e i j d h l
    have k := (marked (phi:=phi) cover one).mpr ⟨_,h,rfl⟩
    rw [e j l] at k;contradiction

  intro e j l
  cases h : (J.press E A phi).agenda.focus (S.written A) t j with
  | none => rfl
  | some r =>
    obtain ⟨i,v⟩ := r
    obtain ⟨d,k,_⟩ := (marked cover one).mp h
    exact False.elim (e k l)

theorem Quiet.down (h : S.Quiet J E t q) (a : i≤q) :
    S.Quiet J E t i := fun _ _ _ b e => h b (Nat.lt_of_lt_of_le e a)

theorem Quiet.initial : S.Quiet J E t 1 :=
  fun _ _ _ b e => Nat.not_le_of_lt e b.positive.1

theorem Quiet.no_visit (h : S.Quiet J E t i)
    (k : (S.poll J E t).role i≠.visit) : S.Pending J E t i :=
  ⟨h,fun k₀ => False.elim (k k₀)⟩

theorem Pending.initial : S.Pending J E t 0 :=
  (Quiet.initial.down (Nat.zero_le _)).no_visit
    (show (S.sample J E t).kind 0≠.visit by simp)

theorem Granted.early (h : S.Granted J E t i j d₀) (g : S.Granted J E t k l d₁)
    (e : i<k) : j<l := by
  have z := (S.poll J E t).earlier_hit h.checks g.checks (issue_lt.mpr e)
  rw [h.hits,g.hits] at z
  exact apply_early.mp z

theorem Granted.unique (h : S.Granted J E t i j d₀) (g : S.Granted J E t k j d₁) :
    i=k ∧ d₀=d₁ := by

  obtain rfl := (S.poll J E t).unique h.checks g.checks (h.hits.trans g.hits.symm)
  exact ⟨rfl,(h.applied.eq g.applied).2⟩

theorem Granted.forced (h : S.Granted J E t i j d₀) (u : S.Pending J E t i) :
    S.Due J E t i j d₀ := by
  refine ⟨h,?_⟩
  intro k l d g f
  have o : i≤l := Nat.le_of_not_gt (u.1 g)
  have a : k<i := by
    by_cases m : i<k
    · exact False.elim (Nat.not_le_of_lt (h.early g m) (Nat.le_of_lt f))
    by_cases m : k=i
    · subst k;exact False.elim (Nat.ne_of_lt f (g.applied.eq h.applied).1)
    omega
  obtain ⟨v,r,s,_⟩ := (S.poll J E t).overlap g.checks h.checks (issue_lt.mpr a)
    (by rw [g.hits];exact before_apply.mpr o)
  rw [g.hit] at s
  rw [g.general] at r
  exact u.2 v g a r s

theorem Due.unique (h : S.Due J E t i j d₀) (g : S.Due J E t k l d₁) :
    i=k ∧ j=l ∧ d₀=d₁ := by
  obtain rfl := Nat.le_antisymm (Nat.le_of_not_gt (h.2 g.1)) (Nat.le_of_not_gt (g.2 h.1))
  obtain ⟨a,b⟩ := h.1.unique g.1
  exact ⟨a,rfl,b⟩


end Dossier
end
end GSH.Mixed.Cold

