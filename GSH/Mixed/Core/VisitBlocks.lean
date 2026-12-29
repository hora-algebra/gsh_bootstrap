module

public import GSH.Mixed.Core.SharedRanks

@[expose] public section

/-!
Block labels of the actual uninterrupted orbit in §18.1.
The initial partial block has number 0. A visit and its subsequent
slots through (but excluding) the next visit have positive number.
A payment at a site always precedes fresh starts there.
-/
set_option autoImplicit false
namespace GSH.Recall
variable {P Q : Line} {f x y z i j m n q : Nat}

theorem Chart.lower (C : Chart) (f n : Nat) : n ≤ C.step f n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (C.adv _)

namespace Line
def earlier (P : Line) (f x : Nat) :=
  first (fun i => decide (x ≤ P.chart.step f i)) x 0

def label (P : Line) (f x : Nat) := P.earlier f (min (x+1) P.bound)
def closing (P : Line) (f : Nat) := P.earlier f P.bound
def arrival (P : Line) (f x : Nat) := P.earlier f x+1

variable (P)
theorem earlier_le : P.earlier f x ≤ i ↔ x ≤ P.chart.step f i := by
  have h : IsFirst (fun j => decide (x ≤ P.chart.step f j)) x 0 (P.earlier f x) := search _ _ _
  constructor
  · intro lt
    by_cases old : P.earlier f x < x
    · exact Nat.le_trans (of_decide_eq_true (h.yes old)) (P.chart.order_time lt _)
    · exact Nat.le_trans (by omega) (P.chart.lower f i)
  intro bound
  by_cases old : i<x
  · exact h.least i (Nat.zero_le _) old (decide_eq_true bound)
  · have := h.upper
    omega

theorem lt_earlier : i < P.earlier f x ↔ P.chart.step f i < x := by
  have e := P.earlier_le (f:=f) (x:=x) (i:=i)
  omega

theorem earlier_def (f x : Nat) : x ≤ P.chart.step f (P.earlier f x) :=
  P.earlier_le.mp (Nat.le_refl _)

theorem earlier_mono (e : x ≤ y) : P.earlier f x ≤ P.earlier f y :=
  P.earlier_le.mpr (Nat.le_trans e (P.earlier_def _ _))

theorem label_le : P.label f x ≤ i ↔ min (x+1) P.bound ≤ P.chart.step f i :=
  P.earlier_le

theorem lt_label : i < P.label f x ↔ P.chart.step f i ≤ x ∧ P.chart.step f i < P.bound := by
  unfold label
  rw [P.lt_earlier]
  omega

theorem label_mono (e : x ≤ y) : P.label f x ≤ P.label f y :=
  P.earlier_mono (by omega)

theorem last (f x : Nat) : P.label f x ≤ P.closing f :=
  P.earlier_mono (Nat.min_le_right _ _)

theorem finish {f : Nat} (endAt : P.bound ≤ x+1) : P.label f x = P.closing f := by
  unfold label closing
  rw [Nat.min_eq_right endAt]

theorem visit (now : P.chart.step f i = x) (live : x < P.bound) :
    P.label f x = i+1 := by
  have lo := (P.lt_label (f:=f) (x:=x) (i:=i)).mpr ⟨Nat.le_of_eq now,by omega⟩
  have up : P.label f x ≤ i+1 := by
    have h : P.chart.step f i < P.chart.step f (i+1) := P.chart.strict_time (Nat.lt_succ_self i) f
    exact P.label_le.mpr (by omega)
  omega

theorem exact_visit (now : P.chart.step f i = x) :
    P.earlier f x = i := by
  have hi := (P.earlier_le (f:=f) (x:=x) (i:=i)).mpr (Nat.le_of_eq now.symm)
  have lo : P.chart.step f i ≤ P.chart.step f (P.earlier f x) := by
    rw [now]
    exact P.earlier_def _ _
  exact Nat.le_antisymm hi (P.chart.time_iff.mp lo)

theorem proceed (basis : P.chart.step f i = x)
    (target : P.chart.step x n = y) (live : y < P.bound) :
    P.label f y=P.label f x+n := by
  have later : P.chart.step f (i+n) = y := by rw [P.chart.step_add,basis,target]
  have time : x ≤ y := by
    rw [←target]
    exact P.chart.order_time (Nat.zero_le n) x
  rw [P.visit later live,P.visit basis (by omega)]
  omega

theorem arrive (f : Nat) (live : x < P.bound) :
    P.label f x ≤ P.arrival f x ∧ P.arrival f x ≤ P.label f x+1 := by
  have past := P.earlier_def f x
  have lo : P.earlier f x ≤ P.label f x := P.earlier_mono (by omega)
  have hi : P.label f x ≤ P.earlier f x+1 := by
    have h : P.chart.step f (P.earlier f x) < P.chart.step f (P.earlier f x+1) := P.chart.strict_time (Nat.lt_succ_self (P.earlier f x)) f
    exact P.label_le.mpr (by omega)
  unfold arrival
  omega

theorem ordinary_arrival (live : x < P.bound) (eq : P.chart.step f i=x) :
    P.arrival f x=P.label f x := by
  rw [arrival,P.exact_visit eq,P.visit eq live]

theorem shortened_arrival (live : x < P.bound)
    (before : x < P.chart.step f (P.earlier f x)) :
    P.arrival f x=P.label f x+1 := by
  have hi : P.label f x ≤ P.earlier f x := P.label_le.mpr (by omega)
  have := P.arrive f live
  unfold arrival at *
  omega

theorem age_gap (old : P.chart.step f i = x)
    (live : y < P.bound) (order : x ≤ y) :
    P.chart.step x (P.label f y-P.label f x) ≤ y := by
  have atx := P.visit old (Nat.lt_of_le_of_lt order live)
  have atMost := P.label_mono (f:=f) order
  have early : i+(P.label f y-P.label f x) < P.label f y := by omega
  have before := (P.lt_label.mp early).1
  rwa [P.chart.step_add,old] at before

theorem cap (test : P.Fewer x n P.bound) :
    P.closing f ≤ P.label f x+n := by
  have lim := (P.fewer_iff (Nat.le_refl _)).mp test
  have near : min (x+1) P.bound ≤ P.chart.step f (P.label f x) := P.earlier_def _ _
  apply P.earlier_le.mpr
  rw [P.chart.step_add]
  by_cases ok : x < P.bound
  · exact Nat.le_trans lim (P.chart.order_start (by omega) _)
  · exact Nat.le_trans (by rw [Chart.step_zero]; omega)
      (P.chart.order_time (m:=0) (n:=n) (Nat.zero_le _) (P.chart.step f (P.label f x)))

theorem across {δ g : Nat} (metric : P.Measured δ g)
    (valid : f < P.bound → P.site f)
    (diff : P.clock δ (min y P.bound) ≤ P.clock δ x+5*(n*δ)) :
    P.label f y ≤ P.label f x+n+1 := by
  by_cases done : P.label f y ≤ P.label f x+n+1
  · exact done
  have high := P.lt_label.mp (show P.label f x+(n+1) < P.label f y by omega)
  rw [P.chart.step_add] at high
  let p := P.chart.step f (P.label f x)
  have ok : P.chart.step p (n+1) ≤ y ∧ P.chart.step p (n+1) < P.bound := high
  have live : p < P.bound :=
    Nat.lt_of_le_of_lt (P.chart.order_time (Nat.zero_le (n+1)) p) ok.2
  have isSite : P.site p := by
    by_cases start : P.label f x=0
    · unfold p at *
      rw [start,Chart.step_zero] at live ⊢
      exact valid live
    · exact P.iterate_sites (by omega) live
  have amount := metric.interval_low isSite ok.2
  have upper := P.ordered δ (show P.chart.step p (n+1) ≤ min y P.bound by omega)
  have before : min (x+1) P.bound ≤ p := P.earlier_def _ _
  have lower := P.ordered δ (show x ≤ p by omega)
  rw [Nat.succ_mul n δ] at amount
  have := metric.pos
  omega

end Line
end GSH.Recall
