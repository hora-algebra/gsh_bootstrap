module

public import Std

@[expose] public section

/-! Integer counting on intervals [a,a+n) for the local and veto
losses. No reliance on a finset library. -/
set_option autoImplicit false
namespace GSH.Counter
open scoped Classical

def sum (f : Nat → Nat) (a : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => sum f a n + f (a+n)

/-- Notice that only real indices in the interval need be checked. -/
theorem sum_mono {f g : Nat → Nat} {a n : Nat}
    (h : ∀ t, a ≤ t → t < a+n → f t ≤ g t) :
    sum f a n ≤ sum g a n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    apply Nat.add_le_add (ih (fun t lo hi => h t lo (by omega)))
    apply h <;> omega

theorem sum_congr {f g : Nat → Nat} {a n : Nat}
    (h : ∀ t, a ≤ t → t < a+n → f t = g t) :
    sum f a n = sum g a n :=
  Nat.le_antisymm (sum_mono (fun t l r => Nat.le_of_eq (h t l r)))
    (sum_mono (fun t l r => Nat.le_of_eq (h t l r).symm))

theorem sum_plus (f g : Nat → Nat) (a n : Nat) :
    sum (fun i => f i + g i) a n = sum f a n + sum g a n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih]; omega

theorem sum_scale (f : Nat → Nat) (a n c : Nat) :
    sum (fun i => f i * c) a n = sum f a n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Nat.add_mul]

theorem sum_const (c a n : Nat) :
    sum (fun _ => c) a n = n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Nat.succ_mul]

theorem sum_swap (f : Nat → Nat → Nat) (a b n m : Nat) :
    sum (fun i => sum (f i) b m) a n =
    sum (fun j => sum (fun i => f i j) a n) b m := by
  induction n with
  | zero => simp only [sum, sum_const, Nat.mul_zero]
  | succ n ih =>
    change sum (fun i => sum (f i) b m) a n + sum (f (a+n)) b m =
      sum (fun j => sum (fun i => f i j) a n + f (a+n) j) b m
    rw [ih, sum_plus]

theorem sum_append (f : Nat → Nat) (a n m : Nat) :
    sum f a (n+m) = sum f a n + sum f (a+n) m := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    change sum f a (n+m) + f (a+(n+m)) = sum f a n + (sum f (a+n) m + f (a+n+m))
    rw [ih, Nat.add_assoc a n m, Nat.add_assoc]

noncomputable def mark (P : Prop) := if P then 1 else 0
noncomputable def cnt (P : Nat → Prop) (a n : Nat) :=
  sum (fun t => mark (P t)) a n

theorem mark_one {P : Prop} (p : P) : mark P = 1 := by simp [mark,p]
theorem mark_zero {P : Prop} (p : ¬P) : mark P = 0 := by simp [mark,p]
theorem mark_cap (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> omega

theorem cnt_mono {P Q : Nat → Prop} {a n : Nat}
    (h : ∀ t, a ≤ t → t < a+n → P t → Q t) :
    cnt P a n ≤ cnt Q a n :=
  sum_mono fun t l r => by
    by_cases p : P t
    · rw [mark_one p, mark_one (h _ l r p)]; exact Nat.le_refl _
    · rw [mark_zero p]; exact Nat.zero_le _

theorem cnt_union {P Q R : Nat → Prop} {a n : Nat}
    (h : ∀ t, a ≤ t → t < a+n → P t → Q t ∨ R t) :
    cnt P a n ≤ cnt Q a n + cnt R a n := by
  unfold cnt; rw [← sum_plus]
  apply sum_mono
  intro t l r
  by_cases p : P t
  · rw [mark_one p]
    rcases h t l r p with q|s
    · rw [mark_one q]; omega
    · rw [mark_one s]; omega
  · rw [mark_zero p]; exact Nat.zero_le _

theorem cnt_append (P : Nat → Prop) (a n m : Nat) :
    cnt P a (n+m) = cnt P a n + cnt P (a+n) m :=
  sum_append _ _ _ _

theorem cnt_all {P : Nat → Prop} {a n : Nat}
    (h : ∀ t, a ≤ t → t < a+n → P t) : cnt P a n = n := by
  calc
    _ = sum (fun _ => 1) a n := sum_congr fun t l r => mark_one (h t l r)
    _ = n := by simp [sum_const]

theorem cnt_cap (P : Nat → Prop) (a n : Nat) :
    cnt P a n ≤ n := by
  calc
    _ ≤ sum (fun _ => 1) a n := sum_mono fun _ _ _ => mark_cap _
    _ = n := by simp [sum_const]

theorem cnt_empty {P : Nat → Prop} {a n : Nat}
    (h : ∀ t, a ≤ t → t < a+n → ¬P t) : cnt P a n = 0 := by
  calc
    _ = sum (fun _ => 0) a n := sum_congr fun t l r => mark_zero (h t l r)
    _ = 0 := by simp [sum_const]

theorem cnt_positive {P : Nat → Prop} {a n t : Nat}
    (l : a ≤ t) (r : t < a+n) (p : P t) : 0 < cnt P a n := by
  have hn : n = ((t-a)+1) + (a+n-t-1) := by omega
  rw [hn, cnt_append P a (t-a+1)]
  have hfirst : cnt P a ((t-a)+1) = cnt P a (t-a) + mark (P (a+(t-a))) := by
    rfl
  rw [hfirst, Nat.add_sub_of_le l, mark_one p]
  omega

theorem cnt_diameter {P : Nat → Prop} {a n D : Nat}
    (h : ∀ x y, a ≤ x → x ≤ y → y < a+n → P x → P y → y ≤ x+D) :
    cnt P a n ≤ D+1 := by
  induction n generalizing a with
  | zero => simp [cnt,sum]
  | succ n ih =>
    by_cases p : P a
    · by_cases short : n ≤ D
      · exact Nat.le_trans (cnt_cap P _ _) (by omega)
      · rw [show n+1 = (D+1) + (n-D) by omega, cnt_append]
        have empty : cnt P (a+(D+1)) (n-D) = 0 :=
          cnt_empty fun y l r py => by
            have := h a y (by omega) (by omega) (by omega) p py
            omega
        rw [empty,Nat.add_zero]; exact cnt_cap P _ _
    · rw [Nat.add_comm n 1,cnt_append]
      have empty : cnt P a 1 = 0 := cnt_empty fun t l r => by
        rw [show t = a by omega]; exact p
      rw [empty, Nat.zero_add]
      exact ih fun x y l o r => h x y (by omega) o (by omega)

/-- Count on a long interval by applying a uniform short-interval
estimate only to subintervals of the original interval. -/
theorem chunks {P : Nat → Prop} {a n W c : Nat} (pos : 0 < W)
    (h : ∀ b m, a ≤ b → b+m ≤ a+n → m ≤ W → cnt P b m ≤ c) :
    W * cnt P a n ≤ (W+n) * c := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases short : n ≤ W
    · exact Nat.mul_le_mul (Nat.le_add_right _ _) (h a n (by omega) (by omega) short)
    have start := h a W (by omega) (by omega) (by omega)
    have rest := ih (n-W) (by omega) (a:=a+W) (fun b m l r => h b m (by omega) (by omega))
    rw [Nat.add_sub_of_le (by omega : W ≤ n)] at rest
    rw [show n = W + (n-W) by omega, cnt_append, Nat.mul_add]
    rw [Nat.add_sub_of_le (by omega : W ≤ n), Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ start) rest

theorem covered {P Q : Nat → Prop} {a n : Nat}
    (h : cnt P a n + cnt Q a n < n) :
    ∃ t, a ≤ t ∧ t < a+n ∧ ¬P t ∧ ¬Q t := by
  by_cases witness : ∃ t, a ≤ t ∧ t < a+n ∧ ¬P t ∧ ¬Q t
  · exact witness
  have full : ∀ t, a ≤ t → t < a+n → P t ∨ Q t := by
    intro t l r
    by_cases p : P t
    · exact Or.inl p
    by_cases q : Q t
    · exact Or.inr q
    exact False.elim (witness ⟨t,l,r,p,q⟩)
  have bound := cnt_union (P := fun t => P t ∨ Q t) (Q := P) (R := Q) (a := a)
    (n := n) (fun _ _ _ s => s)
  rw [cnt_all full] at bound
  omega

end GSH.Counter
