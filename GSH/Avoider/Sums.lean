module

public import GSH.Avoider.Local

@[expose] public section

/-! Integer lengths, finite counts on half-open intervals, and first points. -/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {d : Scale} {a b c e i j t n : Nat} {P Q : Nat → Prop}

namespace Scale
theorem gap_pos (d : Scale) : 0<d.gap := by have := d.enough; omega
theorem g_pos (d : Scale) : 0<d.g := by have := d.width; omega
theorem source (d : Scale) : 0<d.R ∧ d.g ≤ d.R ∧ 100*d.R<d.gap := by
  have := d.g_pos
  have := d.enough
  unfold R
  omega

theorem scale (d : Scale) : d.H < d.g ∧ d.g < d.R ∧ d.R < d.G ∧ d.gap < d.L := by
  have := d.width
  have := d.g_pos
  have := d.gap_pos
  unfold G R L
  omega

theorem reserve (d : Scale) :
    d.R+5*d.H < d.gap ∧ 10*d.gap < d.L/10 ∧ 0<d.L := by
  have := d.width
  have := d.enough
  unfold R L
  omega

def lead (d : Scale) := d.R + 5*d.H
end Scale

def sign (p : Prop) : Nat := if p then 1 else 0

theorem sign_true {p : Prop} (h : p) : sign p=1 := ite_eq_left h
theorem sign_false {p : Prop} (h : ¬p) : sign p=0 := ite_eq_right h
theorem sign_cap (p : Prop) : sign p ≤ 1 := by unfold sign; split <;> omega

def tally (P : Nat → Prop) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally P a n + sign (P (a+n))

theorem tally_eq {m : Nat}
    (agree : ∀ i, i<n → (P (a+i) ↔ Q (b+i))) (size : n=m) :
    tally P a n=tally Q b m := by
  subst m
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih (fun i h => agree i (by omega)),agree n (by omega)]

theorem tally_add (P : Nat → Prop) (a n m : Nat) :
    tally P a (n+m)=tally P a n+tally P (a+n) m := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    rw [←Nat.add_assoc n m, tally,ih,tally,Nat.add_assoc,Nat.add_assoc]

def count (P : Nat → Prop) (a b : Nat) := tally P a (b-a)

namespace count
theorem empty (p : b≤a) : count P a b=0 := by
  rw [count,Nat.sub_eq_zero_of_le p,tally]

theorem snoc (lo : a≤b) : count P a (b+1)=count P a b+sign (P b) := by
  unfold count
  rw [show b+1-a=b-a+1 by omega,tally,Nat.add_sub_of_le lo]

theorem split (P : Nat → Prop) (lo : a≤b) (hi : b≤c) :
    count P a c=count P a b+count P b c := by
  unfold count
  rw [show c-a=b-a+(c-b) by omega, tally_add,Nat.add_sub_of_le lo]

theorem agrees (h : ∀ i, a≤i → i<b → (P i ↔ Q i)) : count P a b=count Q a b :=
  tally_eq (fun t limit => h (a+t) (by omega) (by omega)) rfl

theorem translate (h : ∀ i, a≤i → i<b → (P i ↔ Q (i+t))) :
    count P a b=count Q (a+t) (b+t) :=
  tally_eq (fun i limit => by rw [show a+t+i=a+i+t by omega]; exact h _ (by omega) (by omega))
    (by omega)

theorem bound (P : Nat → Prop) (a b : Nat) : count P a b≤b-a := by
  induction b with
  | zero => rw [empty (by omega)]; omega
  | succ b ih =>
    by_cases low : a≤b
    · rw [snoc low]
      have := sign_cap (P b)
      omega
    rw [empty (by omega)]
    omega

theorem full (h : ∀ i, a≤i → i<b → P i) : count P a b=b-a := by
  induction b with
  | zero => rw [empty (by omega)]; omega
  | succ b ih =>
    by_cases low : a≤b
    · rw [snoc low,sign_true (h _ low (by omega)),ih (fun i k l => h i k (by omega))]
      omega
    rw [empty (by omega)]
    omega

theorem none (h : ∀ i, a≤i → i<b → ¬P i) : count P a b=0 := by
  induction b with
  | zero => exact empty (by omega)
  | succ b ih =>
    by_cases low : a≤b
    · rw [snoc low,sign_false (h _ low (by omega)),ih (fun i k l => h i k (by omega))]
    exact empty (by omega)

theorem le (P : Nat → Prop) {i j : Nat} (a : Nat) (ord : i≤j) :
    count P a i≤count P a j := by
  by_cases ok : a≤i
  · rw [split P ok ord]; omega
  rw [empty (by omega)]
  omega

theorem lt {i j : Nat} (ord : i<j) (found : P i) :
    count P 0 i<count P 0 j := by
  have := le P 0 (show i+1≤j by omega)
  rw [snoc (by omega), sign_true found] at this
  omega

theorem eq_of_rank {i j : Nat} (left : P i) (right : P j)
    (rank : count P 0 i=count P 0 j) : i=j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := lt h left; omega
  · exact h
  · have := lt h right; omega

/-- A count of at least n+1 means there is a point carrying
at least n intervening spacings from an initial lower bound. -/
theorem room {clock : Nat → Nat} {x g : Nat} (number : n<count P a b)
    (initial : ∀ i, a≤i → i<b → P i → x≤clock i)
    (spacing : ∀ i j, a≤i → i<j → j<b → P i → P j → clock i+g≤clock j) :
    ∃ i, a≤i ∧ i<b ∧ P i ∧ x+n*g≤clock i := by
  induction b generalizing n with
  | zero => rw [empty (by omega)] at number; omega
  | succ b ih =>
    have low : a≤b := by
      by_cases l : a≤b
      · exact l
      rw [empty (by omega)] at number
      omega
    have init := fun i l (h : i<b) => initial i l (by omega)
    have apart := fun i j l u (h : j<b) => spacing i j l u (by omega)
    rw [snoc low] at number
    by_cases enough : n<count P a b
    · obtain ⟨i,l,h,r,m⟩ := ih enough init apart
      exact ⟨i,l,by omega,r,m⟩
    have hit : P b := by
      by_cases ok : P b
      · exact ok
      rw [sign_false ok] at number
      omega
    refine ⟨b,low,by omega,hit,?_⟩
    cases n with
    | zero => simpa using initial _ low (by omega) hit
    | succ n =>
      rw [Nat.succ_mul]
      have := sign_cap (P b)
      obtain ⟨i,l,h,r,m⟩ := ih (n:=n) (by omega) init apart
      have := spacing _ _ l h (by omega) r hit
      omega
end count

theorem least_exists (found : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i≤j := by
  obtain ⟨i,h⟩ := found
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ j, j<i ∧ P j
    · obtain ⟨j,lo,w⟩ := earlier
      exact ih j lo w
    · refine ⟨i,h,?_⟩
      intro j k
      apply Nat.le_of_not_gt
      intro lt
      exact earlier ⟨_,lt,k⟩

def first (P : Nat → Prop) := if h : ∃ i, P i then Classical.choose (least_exists h) else 0

theorem first_ok (found : ∃ i, P i) : P (first P) ∧ ∀ j, P j → first P≤j := by
  rw [first,dite_eq_left found]
  exact Classical.choose_spec (least_exists found)

theorem first_le (h : P i) : first P≤i := (first_ok ⟨i,h⟩).2 _ h

theorem first_same (h : P i) (f : ∀ k, P k → i≤k) : first P=i :=
  Nat.le_antisymm (first_le h) (f _ (first_ok ⟨_,h⟩).1)

end
end GSH.Avoider
