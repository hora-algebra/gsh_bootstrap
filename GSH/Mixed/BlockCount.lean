module

public import GSH.Mixed.Orbit

@[expose] public section

/-!
The actual block count is the number of visits weakly
preceding the queried point. It includes a visit right at that
point even when its remaining structural suffix has length zero.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

variable {good : Tape α M D d → Prop} {P : Tape α M D d → Line}
    {δ : Nat} {t : Tape α M D d} {i j k m : Nat}

theorem Marked.count {p : Tape α M D d → Nat → Prop}
    (h : Marked p) (ha : Listed (Symbol α M D d)) (n : Nat) :
    Arc (fun t i j => min n (measure p t j - measure p t i)) := by
  have ok : Bilateral (fun x y a => shade p x a y) := by
    apply Bilateral.families ha
    intro a
    exact (h.raw.include_right a).map
      (fun b => if a.literal.isSome ∧ b then [()] else [])
  unfold Arc headAt
  simp only [measure_between,Nat.add_sub_cancel_left]
  exact tri_band ok (Observable.cap n)

theorem measure_mono {p : Tape α M D d → Nat → Prop} (t : Tape α M D d)
    (h : i≤j) : measure p t i ≤ measure p t j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero h];exact Nat.le_refl _
  | succ j ih =>
    by_cases b : i=j+1
    · rw [b];exact Nat.le_refl _
    have := ih (by omega)
    rw [measure]
    omega

theorem Marked.including {p : Tape α M D d → Nat → Prop}
    (h : Marked p) (ha : Listed (Symbol α M D d)) (n : Nat) :
    Arc (fun t i j => min n (measure p t (j+1) - measure p t (i+1))) := by
  apply ((h.count ha (n+1)).two (h.left.two h.right
      (fun a b => ((if a then 1 else 0),(if b then 1 else 0))))
    (fun x v => min n (x+v.2-v.1))).congr
  intro t i j le _
  rw [measure,measure]
  have := measure_mono (p:=p) t le
  split <;> split <;> omega

def duration (P : Line) (x : Nat) := P.earlier (P.pick 0) (min x P.bound)

def block (P : Line) (x : Nat) := P.label (P.pick 0) x

theorem duration_step (P : Line) (i : Nat) :
    duration P (i+1)=duration P i + if Attend P i then 1 else 0 := by
  by_cases h : Attend P i
  · rw [ite_eq_left h]
    obtain ⟨b,j,e⟩ := h
    unfold duration
    rw [Nat.min_eq_left (Nat.le_of_lt b),P.exact_visit e]
    exact P.visit e b
  rw [ite_eq_right h,Nat.add_zero]
  unfold duration
  apply Nat.le_antisymm _ (P.earlier_mono (by omega))
  apply P.earlier_le.mpr
  have e := P.earlier_def (P.pick 0) (min i P.bound)
  apply Nat.le_of_not_gt
  intro lt
  exact h ⟨by omega,_,Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le lt (Nat.min_le_left _ _)))
    (by omega)⟩

theorem duration_zero (P : Line) : duration P 0=0 :=
  Nat.eq_zero_of_le_zero (P.earlier_le.mpr (by simp))

theorem duration_measured (g : good t) (P : Tape α M D d → Line) (i : Nat) :
    measure (fun t j => good t ∧ Attend (P t) j) t i = duration (P t) i := by
  induction i with
  | zero => exact (duration_zero _).symm
  | succ i ih => rw [measure,duration_step,ih];simp only [g,true_and]

theorem block_measured (g : good t) (P : Tape α M D d → Line) (i : Nat) :
    measure (fun t j => good t ∧ Attend (P t) j) t (i+1) = block (P t) i :=
  duration_measured g P (i+1)

namespace Progression
variable (h : Progression good P δ)
include h

theorem blocks (n : Nat) :
    Arc (fun t i j => good t ∧ block (P t) i+n≤block (P t) j) := by
  apply ((Arc.literal h.regular).two (h.attended.including h.symbols n)
    (fun g k => g ∧ n≤k)).iff
  intro t i j le _
  by_cases k : good t
  · rw [block_measured k P j,block_measured k P i]
    have b : block (P t) i≤block (P t) j := (P t).label_mono le
    simp only [k,true_and]
    omega
  simp [k]

theorem near (n : Nat) :
    Arc (fun t i j => good t ∧ block (P t) j≤block (P t) i+n) := by
  apply ((Arc.literal h.regular).two (h.blocks (n+1)) (fun g q => g ∧ ¬q)).iff
  intro t i j _ _
  by_cases m : good t
  · simp only [m,true_and]
    omega
  simp [m]

theorem clock_age (n : Nat) :
    Arc (fun t i j => good t ∧ block (P t) i+n=block (P t) j) := by
  apply ((h.blocks n).two (h.near n) And).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨a,b⟩,_,c⟩
    exact ⟨a,Nat.le_antisymm b c⟩
  rintro ⟨a,b⟩
  exact ⟨⟨a,Nat.le_of_eq b⟩,a,Nat.le_of_eq b.symm⟩

end Progression
end
end GSH.Mixed.Cold
