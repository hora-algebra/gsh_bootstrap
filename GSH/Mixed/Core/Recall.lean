module

public import Std

@[expose] public section

/-!
The order lemmas behind §§13.5, 21.3, 26.1 and 26.3–26.5.

Number the sites on one chart, inserting the prospective post into
this numbering if necessary. Extend the order beyond its end by fresh
dummy points, advancing by one there. Every position at or beyond the
end then denotes an unavailable target. Theorems in this file do not
prove either the chart hypotheses or the timing and payment rules.
-/

set_option autoImplicit false
namespace GSH.Recall

structure Chart where
  next : Nat → Nat
  mono : ∀ {i j}, i ≤ j → next i ≤ next j
  adv : ∀ i, i < next i

namespace Chart
variable (S : Chart)

def step (i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => S.next (step i k)

@[simp] theorem step_zero (i : Nat) : S.step i 0 = i := rfl
@[simp] theorem step_succ (i k : Nat) : S.step i (k+1) = S.next (S.step i k) := rfl

theorem step_add (i k n : Nat) :
    S.step i (k+n) = S.step (S.step i k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, step_succ, step_succ, ih]

theorem order_start {i j : Nat} (h : i ≤ j) (k : Nat) :
    S.step i k ≤ S.step j k := by
  induction k with
  | zero => exact h
  | succ k ih => exact S.mono ih

theorem order_time {m n : Nat} (h : m ≤ n) (i : Nat) :
    S.step i m ≤ S.step i n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih => exact Nat.le_trans ih (Nat.le_of_lt (S.adv _))

theorem strict_time {m n : Nat} (h : m < n) (i : Nat) :
    S.step i m < S.step i n :=
  Nat.lt_of_lt_of_le (S.adv _) (S.order_time (Nat.succ_le_of_lt h) i)

theorem time_iff {i m n : Nat} : S.step i m ≤ S.step i n ↔ m ≤ n := by
  constructor
  · intro h
    by_cases bad : m ≤ n
    · exact bad
    · exact False.elim (Nat.not_lt_of_le h (S.strict_time (Nat.lt_of_not_le bad) i))
  · exact fun h => S.order_time h i

theorem unique_time {i m n : Nat} (e : S.step i m = S.step i n) : m = n :=
  Nat.le_antisymm (S.time_iff.mp (Nat.le_of_eq e)) (S.time_iff.mp (Nat.le_of_eq e.symm))

def compulsory (c : Nat) : Prop := ∀ i, i < c → S.next i ≤ c

theorem reaches {i c : Nat} (post : S.compulsory c) (hi : i ≤ c) :
    ∃ m, S.step i m = c := by
  by_cases he : i = c
  · exact ⟨0, he⟩
  · have lt : i < c := Nat.lt_of_le_of_ne hi he
    obtain ⟨m,hm⟩ := reaches post (post i lt)
    exact ⟨1+m, (S.step_add i 1 m).trans hm⟩
termination_by c - i
decreasing_by
  have := S.adv i
  omega

theorem old_bound {c s k d : Nat} (old : c ≤ s) (young : k ≤ d) :
    S.step c k ≤ S.step s d :=
  Nat.le_trans (S.order_start old k) (S.order_time young s)

theorem fresh_witness {c s k d : Nat} (young : k ≤ d)
    (late : S.step s d < S.step c k) : s < c := by
  by_cases h : s < c
  · exact h
  · exact False.elim (Nat.not_le_of_lt late (S.old_bound (Nat.le_of_not_lt h) young))


/-- A delay measured from post c, still live beyond the prospective
deadline, has elapsed for strictly fewer than d steps at a hit q within
that deadline. In particular q is on the orbit from s and is nameable
by a strictly positive count. This works even if c's own deadline has
run past the real end. -/
theorem restoreV {s c q d a : Nat} (post : S.compulsory c)
    (within : q ≤ S.step s d) (live : S.step s d < S.step c d)
    (age : S.step c a = q) :
    s < c ∧ a < d ∧ ∃ m, 0 < m ∧ m+a ≤ d ∧ S.step s m = c ∧ S.step s (m+a) = q := by
  have fresh := S.fresh_witness (Nat.le_refl d) live
  have lt : a < d := by
    by_cases h : d ≤ a
    · have hh := S.order_time h c
      omega
    · omega
  obtain ⟨m,hm⟩ := S.reaches post (Nat.le_of_lt fresh)
  have pos : 0 < m := by
    cases m with
    | zero => simp at hm; omega
    | succ m => exact Nat.zero_lt_succ m
  have touch : S.step s (m+a) = q := by rw [step_add,hm,age]
  have count : m+a ≤ d := S.time_iff.mp (Nat.le_trans (Nat.le_of_eq touch) within)
  exact ⟨fresh,lt,m,pos,count,hm,touch⟩

/-- A later on-orbit H must have an aged post strictly later than s.
When the post has already passed at q, that post and q both occur on
the ordinary orbit from s. The elapsed counts add without loss. -/
theorem restoreH_prior {s c q z d a k : Nat} (post : S.compulsory c)
    (within : q ≤ S.step s d) (late : S.step s d < z)
    (age : S.step c a = q) (ref : S.step c k = z) (young : k < d) :
    s < c ∧ a < k ∧ ∃ m, 0 < m ∧ m+a ≤ d ∧ S.step s m = c ∧
      S.step s (m+a) = q ∧ S.step q (k-a) = z := by
  have late' : S.step s d < S.step c k := by rw [ref]; exact late
  have live := Nat.lt_trans late' (S.strict_time young c)
  obtain ⟨fresh,_,m,positive,count,ec,eq⟩ := S.restoreV post within live age
  have lt : a < k := by
    by_cases h : k ≤ a
    · have h1 := S.order_time h c
      omega
    · omega
  have ez : S.step q (k-a) = z := by
    rw [←age, ←step_add, Nat.add_sub_of_le (Nat.le_of_lt lt), ref]
  exact ⟨fresh,lt,m,positive,count,ec,eq,ez⟩

/-- At q itself the fresh post is entered after any cache erasure. If
it is later, it is necessarily reached by the continuation from q.
Either way, the remaining count to H has exactly the indicated suffix
of k steps from c. -/
theorem restoreH_later {s c q z d n k : Nat} (post : S.compulsory c)
    (late : S.step s d < z) (later : q ≤ c) (fromQ : S.step q n = z)
    (ref : S.step c k = z) (young : k < d) :
    s < c ∧ ∃ m, S.step q m = c ∧ n = m + k ∧ (m = 0 ↔ q = c) := by
  have late' : S.step s d < S.step c k := by rw [ref]; exact late
  have fresh := S.fresh_witness (Nat.le_of_lt young) late'
  obtain ⟨m,hm⟩ := S.reaches post later
  have count : n = m+k := by
    apply S.unique_time (i := q)
    rw [fromQ,step_add,hm,ref]
  refine ⟨fresh,m,hm,count,?_⟩
  constructor
  · intro hm0; rw [hm0] at hm; exact hm
  · intro e; apply S.unique_time (i := q); rw [hm,step_zero,e]

/-- At every earlier starting point the first step through the
compulsory post and its fixed suffix achieves the same receipt. -/
theorem common_receipt {c q a : Nat} (post : S.compulsory c)
    (after : S.step c a = q) :
    ∀ i, i < c → ∃ m, 0 < m ∧ S.step i m = c ∧ S.step i (m+a) = q := by
  intro i hi
  obtain ⟨m,hm⟩ := S.reaches post (Nat.le_of_lt hi)
  have pos : 0 < m := by
    cases m with
    | zero => simp at hm; omega
    | succ m => exact Nat.zero_lt_succ m
  exact ⟨m,pos,hm,by rw [step_add,hm,after]⟩

/-- If two choices of past lead to identical successors when compared
on and after the prospective post, their deadlines coincide. -/
theorem common_suffix (T : Chart) {s : Nat} (share : ∀ i, s ≤ i → S.next i = T.next i)
    {i : Nat} (hi : s ≤ i) (k : Nat) : S.step i k = T.step i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have le : i ≤ S.step i k := S.order_time (Nat.zero_le k) i
    rw [step_succ,step_succ,share _ (Nat.le_trans hi le),ih]

/-- If an older post still has a legitimate terminal, the later
prospective deadline cannot be before the seal. -/
theorem terminal_control {s c d stop : Nat} (old : c ≤ s)
    (terminal : stop ≤ S.step c d) : stop ≤ S.step s d :=
  Nat.le_trans terminal (S.order_start old d)

end Chart

/-- A small failure of the preceding statement when a post can be
skipped. Here s=0, c=3, d=3, q=5 and z=7. -/
def skip : Chart :=
  ⟨fun i => i+2, fun {i j} h => Nat.add_le_add_right h 2, fun i => by change i < i + 2; omega⟩

theorem skip_formula (i k : Nat) : skip.step i k = i + 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change skip.step i k + 2 = _
    omega

theorem compulsory_needed :
    ¬skip.compulsory 3 ∧ skip.step 3 1 = 5 ∧ skip.step 3 2 = 7 ∧
      5 ≤ skip.step 0 3 ∧ skip.step 0 3 < 7 ∧ 2 < (3 : Nat) ∧
      ¬ ∃ n, skip.step 0 n = 5 := by
  refine ⟨?_,rfl,rfl,by decide,by decide,by decide,?_⟩
  · intro h; have h' : 4 ≤ 3 := h 2 (by decide); omega
  · rintro ⟨n,hn⟩; rw [skip_formula] at hn; omega

/-! Cache observations and access floors. A cache is viewed in elapsed
visits, with ordinal zero for the latest entered visit. The value
`none` conflates expired, erased, inaccessible and blank entries, all
of which fail the positive post inquiry. A restriction to a maximum
age is intersection with a lower bound on position on the same
uninterrupted orbit. -/

abbrev Cache (P : Type) := Nat → Option P

namespace Cache
variable {P : Type}

def through (a : Nat) (L R : Cache P) : Prop :=
  ∀ i, i ≤ a → L i = R i

def restrict (a : Nat) (L : Cache P) : Cache P :=
  fun i => if i ≤ a then L i else none

def enter (new : Option P) (L : Cache P) : Cache P
  | 0 => new
  | i+1 => L i

theorem equal_visible {a : Nat} {L R : Cache P} (eqv : through a L R) :
    restrict a L = restrict a R := by
  funext i
  by_cases h : i ≤ a
  · simp [restrict, h, eqv i h]
  · simp [restrict, h]

theorem through_enter {a : Nat} {L R : Cache P} (eqv : through a L R)
    (new : Option P) : through (a+1) (enter new L) (enter new R) := by
  intro i h
  cases i with
  | zero => rfl
  | succ i => exact eqv _ (Nat.le_of_succ_le_succ h)

theorem through_restrict {a b : Nat} {L R : Cache P} (eqv : through a L R) :
    through a (restrict b L) (restrict b R) := by
  intro i h
  simp [restrict, eqv i h]

theorem new_restriction {a b : Nat} (h : b ≤ a) (L : Cache P) :
    restrict b (restrict a L) = restrict b L := by
  funext i
  by_cases e : i ≤ b
  · simp [restrict, e, Nat.le_trans e h]
  · simp [restrict, e]

/-- A positive lookup at age c ensures that no younger cell was ever
lost because of the older access floor. -/
theorem accessible_suffix {a c : Nat} {v : P} {L : Cache P}
    (ok : restrict a L c = some v) : restrict c (restrict a L) = restrict c L := by
  apply new_restriction
  by_cases h : c ≤ a
  · exact h
  · simp [restrict,h] at ok

/-- As a result, two old access floors both allowing the witness at c
are indistinguishable on the required suffix even if the older parts of
the two incoming histories differ. -/
theorem restore {a b c : Nat} {v w : P} {L R : Cache P}
    (hl : restrict a L c = some v) (hr : restrict b R c = some w)
    (eqv : through c L R) :
    restrict c (restrict a L) = restrict c (restrict b R) := by
  rw [accessible_suffix hl, accessible_suffix hr, equal_visible eqv]

/-- Later restrictions, later actual visits and a complete erasure are
all allowed. Erasing here is performed before any post at that visit
is entered. No execution can write a previously elapsed slot. -/
inductive Op (P : Type) where
  | visit : Option P → Op P
  | clear : Op P
  | bound : Nat → Op P

def Op.act : Op P → Cache P → Cache P
  | .visit p,L => enter p L
  | .clear,_ => fun _ => none
  | .bound b,L => restrict b L

def Op.age : Op P → Nat → Nat
  | .visit _,a => a+1
  | .clear,a => a
  | .bound _,a => a

theorem through_step {a : Nat} {L R : Cache P} (eqv : through a L R) (o : Op P) :
    through (o.age a) (o.act L) (o.act R) := by
  cases o with
  | visit p => exact through_enter eqv p
  | clear => exact fun _ _ => rfl
  | bound b => exact through_restrict eqv

theorem through_history {a : Nat} {L R : Cache P} (eqv : through a L R)
    (ops : List (Op P)) :
    through (ops.foldl (fun i o => o.age i) a)
      (ops.foldl (fun C o => o.act C) L)
      (ops.foldl (fun C o => o.act C) R) := by
  induction ops generalizing a L R with
  | nil => exact eqv
  | cons op ops ih => exact ih (through_step eqv op)

end Cache
end GSH.Recall
