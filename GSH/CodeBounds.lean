module

public import GSH.Counting

@[expose] public section

/-!
Explicit size bounds for the binary word and table construction of §2.4.
No logarithms occur in the formal statement. The variable part of the
field alphabet has size at most 2^h. The bit length is linear in h+1.
-/

set_option autoImplicit false
namespace GSH.Count

theorem double_drop {x y m : Nat} (h : m*x + x ≤ m*y) (p : 0 < m) :
    2 * x^m ≤ y^m := by
  have aux (n : Nat) : (m+n)*x^n ≤ m*y^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ := Nat.mul_le_mul_right x ih
      have h₂ := Nat.mul_le_mul_right (y^n) h
      have c : x ≤ y := Nat.le_of_mul_le_mul_left (by omega) p
      have h₃ := Nat.mul_le_mul_right x (Nat.pow_le_pow_left c n)
      rw [Nat.pow_succ,Nat.pow_succ]
      grind
  apply Nat.le_of_mul_le_mul_left _ p
  have := aux m
  grind

theorem drop_blocks {x y m : Nat} (h : m*x + x ≤ m*y) (p : 0 < m) (n : Nat) :
    2^n * x^(m*n) ≤ y^(m*n) := by
  rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (double_drop h p) _

/-- Exponential Markov bound. There are four possible ordered bit pairs.
Assign a weight of 6 to (0,1) and a weight of 7 to each of the others. -/
theorem bit_drop (m : Nat) :
    2^m * 27^(9*(64*m)) ≤ 4^(9*(64*m)) * (7^(7*(64*m)) * 6^(2*(64*m))) := by
  have h : 64 * (27^9) + 27^9 ≤ 64 * (4^9 * (7^7 * 6^2)) := by decide
  have g := drop_blocks h (by decide) m
  rw [Nat.pow_mul,Nat.pow_mul 4,Nat.pow_mul 7,Nat.pow_mul 6,← Nat.mul_pow,← Nat.mul_pow]
  exact g

/-- If the proportion of successes is ≥ 1/M, the probability of
M*n independent failures is ≤ 1/2^n. -/
theorem miss_drop {bad good total M : Nat} (h : good+bad=total)
    (p : total ≤ M * good) (q : 0 < M) (n : Nat) :
    2^n * bad^(M*n) ≤ total^(M*n) := by
  apply drop_blocks _ q
  rw [← h,Nat.mul_add]
  omega

namespace Size
def rep (s h : Nat) : Nat := 2^(64*(s+1))*(h+1)
def len (m : Nat) : Nat := 9*(64*m)
def boxes (l c k : Nat) : Nat := 2^k * (l+1)^c
def copies (l c k : Nat) : Nat := boxes l c k * l^2

theorem square_le (t : Nat) (p : 4 ≤ t) : t*t ≤ 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases k : 4 ≤ t
    · have hh := ih k
      have h := Nat.mul_le_mul_left t k
      have h' := Nat.mul_le_mul_left 2 k
      rw [Nat.pow_succ]
      grind
    · rw [show t=3 by omega]
      decide

theorem rep_big (s h : Nat) : (64*(s+1))*(64*(s+1))*(h+1) ≤ rep s h :=
  Nat.mul_le_mul_right _ (square_le _ (by omega))

theorem rep_pos (s h : Nat) : 0 < rep s h :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)

theorem len_pos {m : Nat} (h : 0 < m) : 0 < len m := by unfold len; omega

theorem len_le (s h : Nat) :
    len (rep s h)+1 ≤ 2^(64*(s+1)+h+10) := by
  have c : h+1 ≤ 2^h := Nat.lt_pow_self (by decide)
  have e := Nat.mul_le_mul_left (2^(64*(s+1))) c
  have f : 0 < 2^(64*(s+1)) * (h+1) := rep_pos s h
  rw [Nat.pow_add,Nat.pow_add]
  simp only [len,rep]
  omega

theorem copies_le {s c k l : Nat} (cs : c ≤ s) (ks : k ≤ s) (hl : 0 < l) :
    copies l c k ≤ (l+1)^(2*s+2) := by
  have e := Nat.pow_le_pow_left (show 2 ≤ l+1 by omega) k
  have f := Nat.pow_le_pow_left (show l ≤ l+1 by omega) 2
  have h := Nat.mul_le_mul (Nat.mul_le_mul_right ((l+1)^c) e) f
  rw [← Nat.pow_add,← Nat.pow_add] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by omega) (by omega))

theorem rep_lt (s h : Nat) :
    1 + 2*(h+(64*(s+1)+h+10)*(3*s+2)) < rep s h := by
  apply Nat.lt_of_lt_of_le _ (rep_big s h)
  let t := 64*(s+1)
  have h₁ : t+h+10 ≤ (t+10)*(h+1) := by
    have e := Nat.mul_le_mul_right h (show 1 ≤ t+10 by omega)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h₂ : 1+2*((t+10)*(3*s+2)+1) < t*t := by
    dsimp only [t]
    grind
  have h₃ := Nat.mul_le_mul_right (3*s+2) h₁
  have h₄ := Nat.mul_lt_mul_of_pos_right h₂ (show 0 < h+1 by omega)
  change 1+2*(h+(t+h+10)*(3*s+2)) < t*t*(h+1)
  grind

theorem pairs_small {s h c k f : Nat} (cs : c ≤ s) (ks : k ≤ s)
    (fs : f ≤ 2^h * (len (rep s h)+1)^s) :
    2 * (f * copies (len (rep s h)) c k)^2 < 2^(rep s h) := by
  let l := len (rep s h)
  have z := Nat.mul_le_mul fs (copies_le cs ks (len_pos (rep_pos s h)))
  rw [Nat.mul_assoc,← Nat.pow_add,show s+(2*s+2)=3*s+2 by omega] at z
  have h₁ := Nat.mul_le_mul_left (2^h) (Nat.pow_le_pow_left (len_le s h) (3*s+2))
  rw [← Nat.pow_mul,← Nat.pow_add] at h₁
  have h₂ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_trans z h₁) 2)
  rw [← Nat.pow_mul,← Nat.pow_succ'] at h₂
  apply Nat.lt_of_le_of_lt h₂
  apply Nat.pow_lt_pow_right (by decide)
  have := rep_lt s h
  omega

theorem enough (s h : Nat) : h+3*s+2 < len (rep s h) := by
  have e := rep_big s h
  have c : h+3*s+2 < (64*(s+1))*(64*(s+1))*(h+1) := by grind
  unfold len
  omega

theorem requests_small {s h c k f : Nat} (cs : c ≤ s) (ks : k ≤ s)
    (fs : f ≤ 2^h * (len (rep s h)+1)^s) :
    2 * (f * ((c+1)^len (rep s h) * (len (rep s h)+1)^k)) <
      2^(len (rep s h)^2) := by
  let l := len (rep s h)
  have hl : h+3*s+2 < l := enough s h
  have h₀ : 0 < l := by omega
  have h₁ : l+1 ≤ 2^l := Nat.lt_pow_self (by decide)
  have h₂ : c+1 ≤ 2^s := Nat.le_trans (Nat.succ_le_succ cs) (Nat.lt_pow_self (by decide))
  have e₁ := Nat.le_trans fs (Nat.mul_le_mul_left (2^h) (Nat.pow_le_pow_left h₁ s))
  have e₂ := Nat.mul_le_mul (Nat.pow_le_pow_left h₂ l) (Nat.pow_le_pow_left h₁ k)
  have e₃ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul e₁ e₂)
  simp only [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_succ'] at e₃
  apply Nat.lt_of_le_of_lt e₃
  apply Nat.pow_lt_pow_right (by decide)
  change h+l*s+(s*l+l*k)+1 < l^2
  have e₄ := Nat.mul_lt_mul_of_pos_right hl h₀
  have e₅ := Nat.mul_le_mul_left l ks
  grind

end Size
end GSH.Count
