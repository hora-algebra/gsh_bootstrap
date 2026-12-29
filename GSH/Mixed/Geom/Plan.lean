module

public import GSH.Mixed.Geom.Entry

@[expose] public section

/-! The deterministic per-run shortening, in copy coordinates.
The test b<e protects a deletion when the longer preview lies
before its nominal end. All choices are made on the raw text.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High
open scoped Classical
noncomputable section

structure Plan where
  n : Nat
  q : Nat
  i : Nat
  w : Nat
  b : Nat
  near : Bool

variable {α : Type} {g : RawScale} {R : Raw α g}
namespace Control
variable (K : Control R)

theorem scales : 0 < g.period ∧ 10000*g.base ≤ g.period ∧
    0 < K.τ₀ ∧ 10000*g.d ≤ g.base := by
  have := K.margins
  have := K.early
  have := g.positive
  have h : 10000*g.base ≤ g.period := Nat.mul_le_mul_right g.base K.many
  omega

end Control

namespace Plan
variable (p : Plan) (K : Control R)

structure Good : Prop where
  positive : 0<p.q
  small : p.q ≤ g.d
  large : 2*K.pre ≤ p.n*p.q
  input : p.i*p.q ≤ 3*g.d
  endTrim : (p.n-p.w)*p.q ≤ 3*g.d
  left : p.w ≤ p.b
  right : p.b ≤ p.n

def del : Nat :=
  if K.attempt p.n ∧ p.i+p.n/g.period*g.period ≤ p.n then p.n/g.period*g.period else 0
def e := p.i + p.del K
def cap := if p.b < p.e K then p.n else p.b
def m := p.cap K - p.e K

def chosen : Nat :=
  if p.del K = 0 then p.w else
  if K.τ₀ ≤ p.m K then max p.w (p.e K+K.τ₀) else p.cap K

def v : Nat :=
  if (K.kind p.n).right ∧ K.trim p.n ≤ p.n-p.w then p.n-K.trim p.n else p.chosen K

def copies := p.v K - p.e K

def stamp : Bool := decide (0 < p.del K ∧ p.m K < K.τ₀)

def extra : Bool :=
  decide (p.q ≤ K.Q₀ ∧ 0 < p.del K ∧ (p.n%g.period)*p.q ≤ 20*g.d ∧ p.near=true)

variable {p K}

theorem Good.trim (a : p.Good K) : p.i ≤ 3*g.d ∧ p.n-p.w ≤ 3*g.d := by
  have := a.input
  have := a.endTrim
  have := Nat.le_mul_of_pos_right p.i a.positive
  have := Nat.le_mul_of_pos_right (p.n-p.w) a.positive
  omega

theorem Good.ordered (a : p.Good K) : p.i ≤ p.w ∧ p.w ≤ p.b ∧ p.b ≤ p.n := by
  have l := a.left
  have r := a.right
  have := a.input
  have := a.endTrim
  have := a.large
  have := K.wide
  have := g.positive
  have e := congrArg (· * p.q) (Nat.add_sub_of_le (show p.w ≤ p.n by omega))
  simp only [Nat.add_mul] at e
  by_cases h : p.w<p.i
  · have := Nat.mul_le_mul_right p.q (Nat.le_of_lt h)
    omega
  exact ⟨by omega,l,r⟩

theorem Good.del_ends (a : p.Good K) : p.i ≤ p.e K ∧ p.e K ≤ p.cap K ∧
    p.w ≤ p.cap K ∧ p.cap K ≤ p.n := by
  have := a.ordered
  have hi : p.e K ≤ p.n := by
    unfold e del
    split <;> omega
  have lo : p.i ≤ p.e K := Nat.le_add_right _ _
  unfold cap
  split <;> omega

theorem del_cases (p : Plan) (K : Control R) :
    p.del K = 0 ∨ K.attempt p.n ∧ p.del K = p.n/g.period*g.period ∧
      p.del K + p.n%g.period = p.n := by
  have eq := Nat.mod_add_div p.n g.period
  rw [Nat.mul_comm g.period] at eq
  unfold del
  split
  next h => exact Or.inr ⟨h.1,rfl,by omega⟩
  next _ => exact Or.inl rfl

theorem del_divides (p : Plan) (K : Control R) : g.period ∣ p.del K := by
  rcases p.del_cases K with h | ⟨_,e,_⟩
  · rw [h]; exact Nat.dvd_zero _
  · rw [e]; exact Nat.dvd_mul_left _ _

theorem del_lt (h : p.n<g.period) : p.del K = 0 := by
  unfold del
  rw [Nat.div_eq_of_lt h,Nat.zero_mul]
  split <;> rfl

theorem Good.chosen_bounds (a : p.Good K) :
    p.w ≤ p.chosen K ∧ p.e K ≤ p.chosen K ∧ p.chosen K ≤ p.cap K := by
  have := a.del_ends
  have := a.ordered
  unfold chosen
  have eq := show p.e K = p.i+p.del K from rfl
  unfold m
  split
  · omega
  split <;> omega

theorem Good.active (a : p.Good K) (t : K.kind p.n ≠ .passive) :
    p.e K + 80*g.base ≤ p.w ∧ p.e K+K.τ₀ ≤ p.w ∧ 80*g.base ≤ p.m K := by
  have := K.scales
  have := K.margins
  have := a.trim
  have := a.del_ends
  have := K.onset p.n t
  have := Nat.mod_le p.n g.period
  unfold e m
  change p.i + p.del K + 80*g.base ≤ p.w ∧ p.i + p.del K + K.τ₀ ≤ p.w ∧
    80*g.base ≤ p.cap K - (p.i+p.del K)
  rcases p.del_cases K with h | ⟨_,_,h⟩ <;> omega

theorem Good.active_chosen (a : p.Good K) (t : K.kind p.n ≠ .passive) :
    p.chosen K = p.w := by
  have := a.active t
  have := K.margins
  unfold chosen
  split
  · rfl
  split <;> omega

theorem Good.right_trim (a : p.Good K) (t : (K.kind p.n).right) :
    p.v K = if K.trim p.n ≤ p.n-p.w then p.n-K.trim p.n else p.w := by
  have active := Kind.sides _ |>.mpr (Or.inr t)
  simp only [v,t,true_and,a.active_chosen active]

theorem Good.v_bounds (a : p.Good K) :
    p.w ≤ p.v K ∧ p.e K ≤ p.v K ∧ p.v K ≤ p.n := by
  have := a.del_ends
  have := a.ordered
  have := a.chosen_bounds
  unfold v
  split
  next h =>
    have := a.active (Kind.sides _ |>.mpr (Or.inr h.1))
    omega
  next _ => omega

theorem Good.v_trim (a : p.Good K) : (p.n-p.v K)*p.q ≤ 3*g.d := by
  have := a.v_bounds
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show p.n-p.v K≤p.n-p.w by omega)) a.endTrim

theorem Good.v_default (_a : p.Good K) (t : (K.kind p.n).right = false) :
    p.v K = p.chosen K := by
  simp only [v,t,Bool.false_eq_true,false_and,ite_false]

theorem Good.v_cap (a : p.Good K) (t : (K.kind p.n).right = false) :
    p.v K ≤ p.cap K :=
  (a.v_default t).symm ▸ a.chosen_bounds.2.2

theorem Good.split (a : p.Good K) :
    p.i + p.del K + p.copies K = p.v K := by
  change p.e K + (p.v K-p.e K) = p.v K
  exact Nat.add_sub_of_le a.v_bounds.2.1

theorem Good.retained (a : p.Good K) (t : K.kind p.n ≠ .passive) :
    80*g.base ≤ p.copies K ∧ p.stamp K = false ∧ p.extra K = false := by
  have := a.active t
  have := a.v_bounds
  have := K.margins
  have := K.scales
  have := K.onset _ t
  have := g.positive
  have := Nat.le_mul_of_pos_right (p.n%g.period) a.positive
  unfold copies stamp extra
  simp only [decide_eq_false_iff_not]
  omega

theorem Good.saturation (a : p.Good K) (t : p.stamp K = false) (u : 0<p.del K) :
    K.τ₀ ≤ p.copies K := by
  have := K.margins
  by_cases active : K.kind p.n ≠ .passive
  · have := a.retained active
    omega
  have side : (K.kind p.n).right = false := by
    rw [show K.kind p.n = .passive from Classical.byContradiction active]
    rfl
  have := a.del_ends
  unfold stamp at t
  have h := of_decide_eq_false t
  unfold copies
  rw [a.v_default side]
  unfold chosen
  split
  · omega
  split <;> omega

end Plan
end
end GSH.Mixed.Geom
