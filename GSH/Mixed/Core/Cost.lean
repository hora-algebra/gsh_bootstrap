module

public import GSH.Mixed.Core.FiniteChart

@[expose] public section

/-!
Direct verification of the integer cost in Chapter 13. Here δ denotes
Δ in the paper. Internally every distance is in units of 1/δ. No
real-number approximation or density-limit argument is involved.
-/
set_option autoImplicit false
namespace GSH.Recall.Line

variable (A : Line) (δ : Nat)

def tick (i : Nat) : Nat :=
  if A.pick i < A.bound ∧ A.pick i ≤ i + 40*δ then 1 else 0

def clock : Nat → Nat
  | 0 => 0
  | i+1 => clock i + A.tick δ i

@[simp] theorem clock_zero : A.clock δ 0 = 0 := rfl

theorem clock_succ (i : Nat) : A.clock δ (i+1) = A.clock δ i + A.tick δ i := rfl

theorem unit (i : Nat) : A.tick δ i ≤ 1 := by
  unfold tick
  split <;> omega

theorem ordered {x y : Nat} (h : x ≤ y) : A.clock δ x ≤ A.clock δ y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [clock_succ]; omega

theorem at_most {x y : Nat} (h : x ≤ y) : A.clock δ y ≤ A.clock δ x + (y-x) := by
  induction h with
  | refl => simp
  | @step y h ih => rw [clock_succ]; have := A.unit δ y; have xy : x ≤ y := h; omega

theorem tick_one {i y : Nat} (h : i ≤ y) (live : y < A.bound)
    (fy : A.site y) (near : y ≤ i+40*δ) : A.tick δ i = 1 := by
  have u : A.pick i ≤ y := (search _ _ _).least y h live fy
  exact ite_eq_left ⟨Nat.lt_of_le_of_lt u live,Nat.le_trans u near⟩

theorem near_clock {x y : Nat} (h : x ≤ y) (live : y < A.bound)
    (fy : A.site y) (near : y ≤ x+40*δ) :
    A.clock δ y = A.clock δ x + (y-x) := by
  by_cases e : x = y
  · simp [e]
  have lt : x < y := by omega
  have step := near_clock (x:=x+1) lt live fy (by omega)
  rw [clock_succ, A.tick_one δ h live fy near] at step
  omega
termination_by y - x

theorem slope {x y k : Nat} (live : y < A.bound) (fy : A.site y)
    (h : x+k ≤ y) (width : k ≤ 40*δ) : A.clock δ x+k ≤ A.clock δ y := by
  have o := A.ordered δ (x:=x) (y:=y-k) (by omega)
  have e := A.near_clock δ (x:=y-k) (by omega) live fy (by omega)
  omega

theorem wait_flat {x t : Nat} (h : x ≤ t) (long : t+40*δ ≤ A.pick x) :
    A.clock δ t = A.clock δ x := by
  induction h with
  | refl => rfl
  | @step t h ih =>
    have seen : A.pick x ≤ A.pick t := search_mono _ _ h
    have z : A.tick δ t = 0 := ite_eq_right (by omega)
    rw [clock_succ,z,Nat.add_zero,ih (by omega)]

theorem wait_cost (x : Nat) : A.clock δ (A.pick x) ≤ A.clock δ x + 40*δ := by
  by_cases long : x+40*δ ≤ A.pick x
  · have o := A.at_most δ (x:=A.pick x-40*δ) (y:=A.pick x) (by omega)
    rw [A.wait_flat δ (x:=x) (t:=A.pick x-40*δ) (by omega) (by omega)] at o
    omega
  · by_cases h : x ≤ A.pick x
    · have := A.at_most δ h
      omega
    · have := A.ordered δ (x:=A.pick x) (y:=x) (by omega)
      omega

/-- A site determines cost through itself. Testing the presence of the
current endpoint makes a query reaching beyond it unnecessary. -/
theorem causal {B : Line} {x y : Nat} (order : x ≤ y)
    (liveA : y < A.bound) (liveB : y < B.bound) (fy : A.site y)
    (same : ∀ i, x ≤ i → i ≤ y → A.site i = B.site i) :
    A.clock δ y + B.clock δ x = B.clock δ y + A.clock δ x := by
  by_cases e : x = y
  · subst x; omega
  have lt : x < y := by omega
  have iy : B.site y := (same y order (Nat.le_refl _)).symm.trans fy
  have a : A.pick x ≤ y := (search _ _ _).least _ order liveA fy
  have b : B.pick x ≤ y := (search _ _ _).least _ order liveB iy
  have la : min x A.bound ≤ A.pick x := (search _ _ _).lower
  have lb : min x B.bound ≤ B.pick x := (search _ _ _).lower
  have u : A.site (A.pick x) := (search _ _ _).yes (Nat.lt_of_le_of_lt a liveA)
  have v : B.site (B.pick x) := (search _ _ _).yes (Nat.lt_of_le_of_lt b liveB)
  have eq : A.pick x = B.pick x := by
    apply Nat.le_antisymm
    · exact (search _ _ _).least _ (by omega) (by omega) ((same _ (by omega) b).trans v)
    · exact (search _ _ _).least _ (by omega) (by omega) ((same _ (by omega) a).symm.trans u)
  have step : A.tick δ x = B.tick δ x := by
    unfold tick
    simp [eq,show B.pick x < A.bound by omega,show B.pick x < B.bound by omega]
  have later := causal (x:=x+1) lt liveA liveB fy
    (fun i h => same i (by omega))
  rw [clock_succ, clock_succ,step] at later
  omega
termination_by y-x

/-- Copy of the physical site conditions used in §§13 and 21.
The long gap predicate is required only of compulsory posts. -/
structure Measured (g : Nat) : Prop where
  positive : 0 < g
  order : g ≤ δ
  delay : A.delay = 5*δ
  front : ∀ x, A.theta x ≤ x + 2*δ
  spaced : ∀ x y, x < y → y < A.bound → A.site x → A.site y → x+g ≤ y
  huge : ∀ x y, x < y → y < A.bound → A.site x → A.post y → x+5*δ ≤ y

namespace Measured
variable {A : Line} {δ g : Nat} (h : A.Measured δ g)
include h

theorem pos : 0 < δ := Nat.lt_of_lt_of_le h.positive h.order

theorem gap {x y : Nat} (order : x < y) (live : y < A.bound)
    (a : A.site x) (b : A.site y) : A.clock δ x + g ≤ A.clock δ y :=
  A.slope δ live b (h.spaced x y order live a b) (by have := h.order; omega)

theorem cost_high {p : Nat} (live : p < A.bound) :
    A.clock δ (A.next p) ≤ A.clock δ p + 100*δ := by
  have ord : A.next p ≤ A.ordinary p := by
    rw [next,ite_eq_left live]; exact Nat.min_le_left _ _
  have a := A.ordered δ ord
  have b : A.clock δ (A.ordinary p) ≤ A.clock δ (A.probe p+A.delay)+40*δ :=
    A.wait_cost δ _
  have c : A.clock δ (A.probe p) ≤ A.clock δ (A.theta p)+40*δ :=
    A.wait_cost δ _
  have d := A.at_most δ (x:=p) (y:=A.theta p) (Nat.le_of_lt (A.ahead p))
  have e := A.at_most δ (x:=A.probe p) (y:=A.probe p+A.delay) (by omega)
  have f := h.front p
  have := h.delay
  omega

theorem steps_long {p : Nat} (a : A.site p) (live : A.next p < A.bound) :
    p+5*δ ≤ A.next p := by
  have p0 := Nat.lt_trans (A.next_adv p) live
  have adv := A.next_adv p
  by_cases c : A.force p ≤ A.ordinary p
  · have eq : A.next p = A.force p := by rw [next,ite_eq_left p0,Nat.min_eq_right c]
    apply h.huge p _ adv live a
    rw [eq] at live ⊢
    exact (search _ _ _).yes live
  · have eq : A.next p = A.ordinary p := by rw [next,ite_eq_left p0,Nat.min_eq_left (by omega)]
    have f : min (A.theta p) A.bound ≤ A.probe p := (search _ _ _).lower
    have s : min (A.probe p + A.delay) A.bound ≤ A.ordinary p := (search _ _ _).lower
    have := h.delay
    have := A.ahead p
    omega

theorem cost_low {p : Nat} (a : A.site p) (live : A.next p < A.bound) :
    A.clock δ p + 5*δ ≤ A.clock δ (A.next p) :=
  A.slope δ live (A.next_site live) (h.steps_long a live) (by omega)


theorem interval_low {p n : Nat} (start : A.site p)
    (live : A.chart.step p n < A.bound) :
    A.clock δ p + 5*(n*δ) ≤ A.clock δ (A.chart.step p n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Nat.lt_trans (A.chart.strict_time (Nat.lt_succ_self n) p) live
    have a : A.site (A.chart.step p n) := by
      cases n with
      | zero => exact start
      | succ n => exact A.iterate_sites (Nat.zero_lt_succ _) e
    have b : A.clock δ (A.chart.step p n) + 5*δ ≤ A.clock δ (A.chart.step p (n+1)) :=
      h.cost_low a live
    have := ih e
    rw [Nat.succ_mul n δ]
    omega

theorem interval_high {p n : Nat} (start : p < A.bound) :
    A.clock δ (min (A.chart.step p n) A.bound) ≤ A.clock δ p + 100*(n*δ) := by
  induction n with
  | zero => simp [Nat.min_eq_left (Nat.le_of_lt start)]
  | succ n ih =>
    rw [Nat.succ_mul n δ]
    by_cases early : A.chart.step p n < A.bound
    · have b : A.chart.step p (n+1) ≤ A.bound := A.next_bounded early
      have c : A.clock δ (A.chart.step p (n+1)) ≤ A.clock δ (A.chart.step p n) + 100*δ :=
        h.cost_high early
      rw [Nat.min_eq_left b]
      rw [Nat.min_eq_left (Nat.le_of_lt early)] at ih
      omega
    · have b := A.absorb (Nat.le_succ n) (Nat.le_of_not_gt early)
      rw [Nat.min_eq_right b]
      rw [Nat.min_eq_right (Nat.le_of_not_gt early)] at ih
      omega

theorem interval_high_live {p n : Nat} (live : A.chart.step p n < A.bound) :
    A.clock δ (A.chart.step p n) ≤ A.clock δ p + 100*(n*δ) := by
  have start : p < A.bound :=
    Nat.lt_of_le_of_lt (A.chart.order_time (m:=0) (Nat.zero_le n) p) live
  simpa [Nat.min_eq_left (Nat.le_of_lt live)] using h.interval_high (n:=n) start

/-- In particular a search body does not cost more than 100 even
when its final default successor is missing or is the stop. -/
theorem approach {p x : Nat} (start : p < A.bound) (hxp : x ≤ A.next p) :
    A.clock δ x ≤ A.clock δ p + 100*δ :=
  Nat.le_trans (A.ordered δ hxp) (h.cost_high start)

end Measured

/-- Zero-based rank among the sites whose cost is at least T.
A later upper cutoff on cost is irrelevant at a site which passes it. -/
def rank (T : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => rank T i + (if A.site i ∧ T ≤ A.clock δ i then 1 else 0)

theorem rank_succ (T i : Nat) : A.rank δ T (i+1) =
    A.rank δ T i + (if A.site i ∧ T ≤ A.clock δ i then 1 else 0) := rfl

theorem rank_mono (T : Nat) {x y : Nat} (h : x ≤ y) :
    A.rank δ T x ≤ A.rank δ T y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank_succ]; omega

theorem rank_strict {T x y : Nat} (order : x < y)
    (start : A.site x) (ok : T ≤ A.clock δ x) : A.rank δ T x < A.rank δ T y := by
  have later := A.rank_mono δ T order
  change A.rank δ T (x+1) ≤ _ at later
  rw [rank_succ,ite_eq_left ⟨start,ok⟩] at later
  exact later

theorem rank_unique {T x y : Nat} (fx : A.site x) (fy : A.site y)
    (hx : T ≤ A.clock δ x) (hy : T ≤ A.clock δ y)
    (e : A.rank δ T x = A.rank δ T y) : x = y := by
  by_cases old : x < y
  · have := A.rank_strict δ old fx hx; omega
  by_cases new : y < x
  · have := A.rank_strict δ new fy hy; omega
  omega

namespace Measured
variable {A : Line} {δ g : Nat} (h : A.Measured δ g)
include h

theorem rank_bound {T y : Nat} (fy : A.site y) (live : y < A.bound)
    (ok : T ≤ A.clock δ y) : T + A.rank δ T y * g ≤ A.clock δ y := by
  have any : ∀ x z, x ≤ z → z < A.bound → A.site z → T ≤ A.clock δ z →
      T + A.rank δ T x * g ≤ A.clock δ z := by
    intro x
    induction x with
    | zero =>
      intro z _ _ _ hT
      change T + 0*g ≤ _
      simpa using hT
    | succ x ih =>
      intro z xz live' fz hT
      rw [rank_succ]
      split
      · next cond =>
        have xz' : x < z := xz
        have e := ih x (Nat.le_refl _) (Nat.lt_trans xz' live') cond.1 cond.2
        have b := h.gap xz' live' cond.1 fz
        rw [Nat.succ_mul]
        omega
      · exact ih z (by omega) live' fz hT
  exact any y y (Nat.le_refl _) live fy ok

theorem rank_index {T y k : Nat} (fy : A.site y) (live : y < A.bound)
    (ok : T ≤ A.clock δ y) (band : A.clock δ y ≤ T+k) :
    A.rank δ T y + 1 ≤ k / g + 1 := by
  have := h.rank_bound fy live ok
  exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le h.positive).mpr (by omega))

theorem order_iff {x y : Nat} (fx : A.site x) (fy : A.site y)
    (lx : x < A.bound) (_ly : y < A.bound) :
    A.clock δ x ≤ A.clock δ y ↔ x ≤ y := by
  constructor
  · intro hxy
    by_cases bad : y < x
    · have := h.gap bad lx fy fx
      have := h.positive
      omega
    · omega
  · exact fun xy => A.ordered δ xy

end Measured

/-! Clocks from distinct virtual prefixes can have different absolute
values. The relative difference is bounded by the width of the
uncertain collar and vanishes between any two later positions. -/
namespace Common
variable {A B : Line} {s δ g : Nat} (same : A.Common B s)
include same

theorem later_clock {x y : Nat} (far : A.theta s ≤ x) (order : x ≤ y) :
    A.clock δ y + B.clock δ x = B.clock δ y + A.clock δ x := by
  induction order with
  | refl => exact Nat.add_comm _ _
  | @step y p ih =>
    have fy : A.theta s ≤ y := Nat.le_trans far p
    have tq : A.tick δ y = B.tick δ y := by
      unfold tick
      rw [same.pick fy,same.stop]
    rw [clock_succ,clock_succ,tq]
    omega

theorem discrepancy {x : Nat} (hA : A.Measured δ g)
    (far : A.theta s ≤ x) :
    A.clock δ x + B.clock δ s ≤ B.clock δ x + A.clock δ s + 2*δ := by
  have e := same.later_clock (δ:=δ) (Nat.le_refl _) far
  have f := hA.front s
  have st := Nat.le_of_lt (A.ahead s)
  have a := A.at_most δ st
  have b := B.ordered δ st
  omega

end Common
end GSH.Recall.Line
