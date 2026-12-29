module

public import GSH.Mixed.Core.Recent

@[expose] public section

/-!
Cost and rank budgets for an operative history. Its single short
edge may be on either side of an incoming end. Ages are counted
in stored positions, independently of cache restrictions.
-/
set_option autoImplicit false
namespace GSH.Recall
variable {A : Line} {P : Path A} {δ g x y z t i w : Nat}

def budget (δ w : Nat) := 200*((w+10)*δ)

def threshold (A : Line) (δ w q : Nat) := A.clock δ q-budget δ w
def ordinalAt (A : Line) (δ w q x : Nat) := A.rank δ (threshold A δ w q) x+1

namespace Path
theorem next_equal (now : P.recent t i=some x) (before : P.recent t (i+1)=some y)
    (early : x ≤ A.next y) (none : ¬ P.Short t i) :
    x=A.next y := by
  apply Nat.le_antisymm early
  exact Nat.le_of_not_lt (fun strict => none ⟨y,x,before,now,strict⟩)

namespace Operative
variable (r : P.Operative w t) (m : A.Measured δ g) (live : t ≤ P.last)
include r live

theorem order (age : i ≤ w) (site : P.recent t i=some y) : y ≤ P.time t := by
  induction i generalizing y with
  | zero => rw [P.newest _ live] at site; exact Nat.le_of_eq (Option.some.inj site).symm
  | succ i ih =>
    obtain ⟨x,early,lt,_⟩ := r.edge i age _ site
    exact Nat.le_trans (Nat.le_of_lt lt) (ih (by omega) early)

include m

theorem high (age : i ≤ w) (site : P.recent t i=some y) :
    P.cost δ t ≤ A.clock δ y + 100*(i*δ) := by
  induction i generalizing y with
  | zero =>
    rw [P.newest _ live] at site
    rw [←Option.some.inj site]
    simp [Path.cost]
  | succ i ih =>
    obtain ⟨x,early,_,short⟩ := r.edge i age _ site
    have upper := m.approach (r.sites _ age _ site).1 short
    have := ih (by omega) early
    rw [Nat.succ_mul i δ]
    omega

theorem ordinary (age : i ≤ w) (site : P.recent t i=some y)
    (all : ∀ k, k<i → ¬ P.Short t k) :
    A.clock δ y+5*(i*δ) ≤ P.cost δ t := by
  induction i generalizing y with
  | zero =>
    rw [P.newest _ live] at site
    rw [←Option.some.inj site]
    simp [Path.cost]
  | succ i ih =>
    obtain ⟨x,early,_,short⟩ := r.edge i age _ site
    have exactNext := next_equal early site short (all i (by omega))
    have xlive := (r.sites _ (by omega) _ early).1
    rw [exactNext] at xlive
    have lower := m.cost_low (r.sites _ age _ site).2 xlive
    rw [←exactNext] at lower
    have := ih (by omega) early (fun k l => all k (by omega))
    rw [Nat.succ_mul i δ]
    omega

theorem low (age : i ≤ w) (site : P.recent t i=some y) :
    A.clock δ y+5*(i*δ) ≤ P.cost δ t+5*δ := by
  induction i generalizing y with
  | zero =>
    rw [P.newest _ live] at site
    rw [←Option.some.inj site]
    simp [Path.cost]
  | succ i ih =>
    obtain ⟨x,early,lt,short⟩ := r.edge i age _ site
    rw [Nat.succ_mul i δ]
    by_cases small : P.Short t i
    · have full := r.ordinary m live (by omega) early
        (fun k l old => r.only _ _ l age old small)
      have := A.ordered δ (Nat.le_of_lt lt)
      omega
    have exactNext := next_equal early site short small
    have xlive := (r.sites _ (by omega) _ early).1
    rw [exactNext] at xlive
    have lower := m.cost_low (r.sites _ age _ site).2 xlive
    rw [←exactNext] at lower
    have := ih (by omega) early
    omega

theorem limited {b : Nat} (age : i ≤ w) (site : P.recent t i=some y)
    (near : P.cost δ t ≤ A.clock δ y+b*δ) : i ≤ b/5+1 := by
  have := r.low m live age site
  have small : 5*i ≤ b+5 := by
    apply Nat.le_of_mul_le_mul_right _ m.pos
    rw [Nat.mul_assoc 5,Nat.add_mul]
    omega
  omega

theorem inBudget (age : i ≤ w) (site : P.recent t i=some y) :
    threshold A δ w (P.time t) ≤ A.clock δ y := by
  have hi := r.high m live age site
  unfold threshold budget
  unfold Path.cost at hi
  have := Nat.mul_le_mul_right δ age
  rw [Nat.add_mul]
  omega

theorem ordinal_bound (age : i ≤ w) (site : P.recent t i=some y) :
    1 ≤ ordinalAt A δ w (P.time t) y ∧
    ordinalAt A δ w (P.time t) y ≤ budget δ w/g+1 := by
  obtain ⟨active,valid⟩ := r.sites _ age _ site
  have := A.ordered δ (r.order live age site)
  refine ⟨Nat.succ_pos _,m.rank_index valid active (r.inBudget m live age site) ?_⟩
  unfold threshold
  omega

theorem after {a : Nat} (wide : A.clock δ a+budget δ w < P.cost δ t)
    (age : i ≤ w) (site : P.recent t i=some y) : a < y := by
  have := r.inBudget m live age site
  unfold threshold at this
  unfold Path.cost at wide
  apply Nat.lt_of_not_le
  intro before
  have := A.ordered δ before
  omega

end Operative
end Path
end GSH.Recall
