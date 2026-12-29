module

public import GSH.Mixed.Core.Reinstate

@[expose] public section

/-! Section 24.3, the reverse band and the common post appointment.
General hits may be arbitrarily close in these statements. The
no-omission and other losses are separate from merely finding the
band. -/
set_option autoImplicit false

namespace GSH.Recall.Path
open Line
variable {A : Line} {δ g : Nat} (P : Path A)

def cost (δ i : Nat) := A.clock δ (P.time i)

theorem monotone (δ : Nat) {i j : Nat} (order : i ≤ j) (live : j ≤ P.last) :
    P.cost δ i ≤ P.cost δ j := A.ordered δ (P.order order live)

theorem at_most (h : A.Measured δ g) {i : Nat} (inside : i < P.last) :
    P.cost δ (i+1) ≤ P.cost δ i + 100*δ :=
  h.approach (P.live i (Nat.le_of_lt inside)) (P.upper i inside)

theorem cost_upper (h : A.Measured δ g) {i j : Nat} (order : i ≤ j) (live : j ≤ P.last) :
    P.cost δ j ≤ P.cost δ i + 100*((j-i)*δ) := by
  induction order with
  | refl => simp
  | @step j e ih =>
    have le : i ≤ j := e
    have t := ih (by omega)
    have z := P.at_most h live
    rw [show j.succ - i = (j-i)+1 by omega,Nat.succ_mul (j-i) δ]
    simp only [Nat.succ_eq_add_one]; omega

theorem cost_lower (h : A.Measured δ g) {i j : Nat} (order : i ≤ j) (live : j ≤ P.last) :
    P.cost δ i + (j-i)*g ≤ P.cost δ j := by
  induction order with
  | refl => simp
  | @step j e ih =>
    have le : i ≤ j := e
    have t := ih (by omega)
    have z : P.cost δ j + g ≤ P.cost δ (j+1) :=
      h.gap (P.growing j live) (P.live _ live) (P.atSite j (by omega)) (P.atSite _ live)
    rw [show j.succ - i = (j-i)+1 by omega,Nat.succ_mul (j-i) g]
    simp only [Nat.succ_eq_add_one]; omega

/-- First actual visit after crossing a threshold T, including
equality at the very first visit. -/
theorem crossing (h : A.Measured δ g) {T j : Nat} (live : j ≤ P.last)
    (early : P.cost δ 0 ≤ T) (late : T ≤ P.cost δ j) :
    ∃ k, k ≤ j ∧ T ≤ P.cost δ k ∧ P.cost δ k ≤ T + 100*δ ∧
      ∀ i, i < k → P.cost δ i < T := by
  let test := fun i => decide (T ≤ P.cost δ i)
  let k := first test (j+1) 0
  have spec : IsFirst test (j+1) 0 k := search _ _ _
  have endk := spec.least j (Nat.zero_le _) (Nat.lt_succ_self _) (decide_eq_true late)
  have ok : T ≤ P.cost δ k := of_decide_eq_true (spec.yes (by omega))
  have prior : ∀ i, i < k → P.cost δ i < T := by
    intro i lt
    by_cases reached : T ≤ P.cost δ i
    · have := spec.least i (Nat.zero_le _) (by omega) (decide_eq_true reached)
      omega
    · omega
  refine ⟨k,endk,ok,?_,prior⟩
  by_cases isZero : k = 0
  · rw [isZero]; omega
  have small := prior (k-1) (by omega)
  have steps := P.at_most h (i:=k-1) (by omega)
  rw [show k-1+1=k by omega] at steps <;> omega

def InBand (δ H i j : Nat) : Prop :=
  P.cost δ i + 100*(H*δ) ≤ P.cost δ j ∧
  P.cost δ j ≤ P.cost δ i + 110*(H*δ)

/-- w+1 successive actual visits in the reverse band. -/
theorem reverse (h : A.Measured δ g) {j H w : Nat}
    (live : j ≤ P.last) (room : P.cost δ 0 + 110*(H*δ) ≤ P.cost δ j)
    (count : 100*(w+1) ≤ 10*H) :
    ∃ k, k+w < j ∧ ∀ i, k ≤ i → i ≤ k+w → P.InBand δ H i j := by
  obtain ⟨k,order,a,b,_⟩ := P.crossing h (T:=P.cost δ j - 110*(H*δ))
    live (by omega) (by omega)
  have width := Nat.mul_le_mul_right δ count
  rw [Nat.mul_assoc 100, Nat.mul_assoc 10, Nat.succ_mul w δ] at width
  have kc : k+w < j := by
    by_cases bad : j ≤ k+w
    · have upper := P.cost_upper h order live
      have := Nat.mul_le_mul_right δ (show j-k ≤ w by omega)
      have := h.pos
      omega
    · omega
  refine ⟨k,kc,?_⟩
  intro i ki iw
  have hi := P.cost_upper h ki (by omega)
  have lo := P.monotone δ ki (by omega)
  have := Nat.mul_le_mul_right δ (show i-k ≤ w by omega)
  exact ⟨by omega,by omega⟩

variable {P} {R d i j H p a s : Nat}

/-- The aged post in a paying V installation is later than each
admissible first rank s proposed from a high sender in the reverse
band. No side is required to guess its earlier history. -/
theorem later_than_slot (h : A.Measured δ g) (w : P.Witness R d i j)
    (large : d+10 ≤ H) (band : P.InBand δ H p j)
    (early : A.clock δ s ≤ P.cost δ p + 500*δ) : s < P.time i := by
  have upper := P.cost_upper h (Nat.le_of_lt w.order) w.inside
  have width := Nat.mul_le_mul_right δ (show j-i+10 ≤ H by have := w.young; omega)
  rw [Nat.add_mul] at width
  have pos := h.pos
  have := band.1
  by_cases bad : P.time i ≤ s
  · have hi : P.cost δ i ≤ A.clock δ s := A.ordered δ bad
    omega
  · omega

theorem orbit_release (h : A.Measured δ g) (w : P.Witness R d i j)
    (large : d+100 ≤ H) (band : P.InBand δ H p j)
    (start : P.time p ≤ s) (site : A.site s)
    (early : A.clock δ s ≤ P.cost δ p + 500*δ) :
    ∃ n k, ∃ live : A.chart.step s n < A.bound,
      0 < k ∧ n = k + (j-i) ∧ (H+1)/2 ≤ n ∧ n ≤ 30*H ∧
      Aligned P (fresh A s n site live) s i j k n ∧
      (fresh A s n site live).Witness R d k n ∧
      (∀ age, age ≤ R → P.recent j age = (fresh A s n site live).recent n age) := by
  have later := later_than_slot h w (by omega) band early
  have same : A.Common A s :=
    ⟨rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,rfl⟩
  obtain ⟨n,k,live,pk,time,aligned,hit⟩ := forced_alignment same site w later
  have eq : A.chart.step s n = P.time j := aligned.finish.symm
  have lim := h.high_orbit (H:=H) (by omega) site start early
    (P.live j w.inside) band.1 band.2 eq
  exact ⟨n,k,live,pk,time,lim.1,lim.2,aligned,hit,aligned.recent w.mature⟩

end GSH.Recall.Path
