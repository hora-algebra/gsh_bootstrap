import GSH.PositiveForm.Width

/-!
# Two readings of one dictionary

This is identity (1.7) of the manuscript. The alphabet is Bool, with
a = false and b = true. After the initial a there are two possible
orientations for the readings. A block aaa preserves the orientation
and a block ba interchanges the readings. Only the original orientation
can stop.

The arguments here are independent of the general upper bound.
-/

set_option autoImplicit false
namespace GSH.Examples.TwoParses
open GSH.PositiveForm

abbrev a := false
abbrev b := true

def single (u : Word Bool) : Lang Bool := fun w => w = u

/-- The three dictionary words a³, b and aba. -/
def D : Lang Bool := fun w => w = [a, a, a] ∨ w = [b] ∨ w = [a, b, a]

/-- D* a ∩ a D*. -/
def readings : Lang Bool :=
  both (join (Iter D) (single [a])) (join (single [a]) (Iter D))

def triples : Lang Bool := Iter (single [a, a, a])
def chunk : Lang Bool := join (single [b, a]) triples

/-- a (a³)* (ba (a³)* ba (a³)*)*. -/
def paired : Lang Bool :=
  join (single [a]) (join triples (Iter (join chunk chunk)))

private theorem unfold_iter (L : Lang Bool) (w : Word Bool) :
    Iter L w ↔ w = [] ∨ join L (Iter L) w := by
  constructor
  · intro h
    cases h with
    | nil => exact .inl rfl
    | cons hx hy => exact .inr ⟨_, _, hx, hy, rfl⟩
  · rintro (rfl | ⟨x, y, hx, hy, rfl⟩)
    · exact .nil
    · exact .cons hx hy

/-! ## Reading from the left -/

/-- One reading of the remaining input, with or without a final a. -/
private def read (last : Bool) (w : Word Bool) : Prop :=
  ∃ u, Iter D u ∧ w = u ++ (if last then [a] else [])

private theorem read_step (k : Bool) (w : Word Bool) :
    read k w ↔ w = (if k then [a] else []) ∨
      ∃ v, (w = a :: a :: a :: v ∨ w = b :: v ∨ w = a :: b :: a :: v) ∧ read k v := by
  constructor
  · rintro ⟨u, h, rfl⟩
    cases h with
    | nil => exact .inl rfl
    | @cons x y hx hy =>
      refine .inr ⟨y ++ (if k then [a] else []), ?_, y, hy, rfl⟩
      rcases hx with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  · rintro (rfl | ⟨v, h, u, hu, rfl⟩)
    · exact ⟨[], .nil, rfl⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨_, Iter.cons (p := [a, a, a]) (.inl rfl) hu, rfl⟩
    · exact ⟨_, Iter.cons (p := [b]) (.inr (.inl rfl)) hu, rfl⟩
    · exact ⟨_, Iter.cons (p := [a, b, a]) (.inr (.inr rfl)) hu, rfl⟩

private theorem read_b (k : Bool) (v : Word Bool) :
    read k (b :: v) ↔ read k v := by
  rw [read_step]
  cases k <;> simp [a, b]

private theorem read_ax (k x : Bool) (v : Word Bool) :
    read k (a :: x :: v) ↔ ∃ z, v = a :: z ∧ read k z := by
  rw [read_step]
  cases k <;> cases x <;> simp [a, b]

/-- In orientation k, the reading with suffix k is at a dictionary
boundary. The other reading includes one extra a at the front. -/
private def parse (k : Bool) (w : Word Bool) := read k w ∧ read (!k) (a :: w)

private def step (R : Bool → Lang Bool) (k : Bool) (w : Word Bool) :=
  (k = false ∧ w = []) ∨
  (∃ v, w = a :: a :: a :: v ∧ R k v) ∨
  (∃ v, w = b :: a :: v ∧ R (!k) v)

private theorem parse_step (k : Bool) (w : Word Bool) :
    parse k w ↔ step parse k w := by
  cases w with
  | nil =>
    unfold parse step
    rw [read_step k [], read_step (!k) [a]]
    cases k <;> simp [a, b]
  | cons x w =>
    cases x with
    | true =>
      simp [parse, step, read_b, read_ax, a, b, and_comm]
      constructor
      · rintro ⟨h, z, rfl, g⟩
        exact ⟨z, rfl, h, g⟩
      · rintro ⟨z, rfl, h, g⟩
        exact ⟨h, z, rfl, g⟩
    | false =>
      cases w with
      | nil => simp [parse, step, read_ax, a, b]
      | cons y w =>
        cases y <;> simp [parse, step, read_ax, a, b]
        constructor
        · rintro ⟨⟨z, rfl, h⟩, g⟩
          exact ⟨z, rfl, h, g⟩
        · rintro ⟨z, rfl, h, g⟩
          exact ⟨⟨z, rfl, h⟩, g⟩

/-! ## The paired expression satisfies the same recursion -/

private def blocks : Bool → Lang Bool
  | false => Iter (join chunk chunk)
  | true => join chunk (Iter (join chunk chunk))

private def form (k : Bool) : Lang Bool := join triples (blocks k)

/-- When a b is read, one chunk disappears and the required parity flips. -/
private theorem blocks_step (k : Bool) (w : Word Bool) :
    blocks k w ↔ (k = false ∧ w = []) ∨ ∃ v, w = b :: a :: v ∧ form (!k) v := by
  cases k with
  | false =>
    rw [blocks, unfold_iter]
    constructor
    · rintro (rfl | ⟨_, z, ⟨_, y, ⟨_, u, rfl, hu, rfl⟩, hy, rfl⟩, hz, rfl⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨u ++ (y ++ z), by simp, u, y ++ z, hu, ⟨y, z, hy, hz, rfl⟩, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨_, rfl, u, _, hu, ⟨y, z, hy, hz, rfl⟩, rfl⟩)
      · exact .inl rfl
      · have hx : chunk (b :: a :: u) := ⟨[b, a], u, rfl, hu, rfl⟩
        exact .inr ⟨_, z, ⟨_, y, hx, hy, rfl⟩, hz, by simp⟩
  | true =>
    constructor
    · rintro ⟨_, z, ⟨_, u, rfl, hu, rfl⟩, hz, rfl⟩
      exact .inr ⟨u ++ z, by simp, u, z, hu, hz, rfl⟩
    · rintro (⟨h, _⟩ | ⟨_, rfl, u, z, hu, hz, rfl⟩)
      · contradiction
      exact ⟨b :: a :: u, z, ⟨[b, a], u, rfl, hu, rfl⟩, hz, rfl⟩

private theorem form_step (k : Bool) (w : Word Bool) :
    form k w ↔ step form k w := by
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    cases hu with
    | nil =>
      rcases (blocks_step k v).mp hv with h | h
      · exact .inl h
      exact .inr (.inr h)
    | @cons x t h ht =>
      change x = [a, a, a] at h
      subst x
      exact .inr (.inl ⟨t ++ v, rfl, t, v, ht, hv, rfl⟩)
  · rintro (h | ⟨v, rfl, t, z, ht, hz, rfl⟩ | h)
    · exact ⟨[], w, .nil, (blocks_step k w).mpr (.inl h), rfl⟩
    · exact ⟨_, z, Iter.cons (p := [a, a, a]) rfl ht, hz, rfl⟩
    · exact ⟨[], w, .nil, (blocks_step k w).mpr (.inr h), rfl⟩

private theorem parse_iff (k : Bool) (w : Word Bool) : parse k w ↔ form k w := by
  rw [parse_step, form_step]
  unfold step
  apply or_congr Iff.rfl
  apply or_congr <;> apply exists_congr <;> intro v <;>
    apply and_congr_right <;> intro eq <;> subst w
  · exact parse_iff k v
  · exact parse_iff (!k) v
termination_by w.length
decreasing_by all_goals rw [eq]; simp; omega

/-- Identity (1.7), over a = false, b = true. -/
theorem identity : readings = paired := by
  apply GSH.ext
  intro w
  cases w with
  | nil => simp [readings, both, join, single, paired]
  | cons x w =>
    cases x with
    | true => simp [readings, both, join, single, paired, a]
    | false =>
      simpa [parse, read, readings, both, paired, form, blocks, join, single, a, and_comm]
        using parse_iff false w

/-! ## The ordinary expression -/

private def aaa : Expr Bool := .cat (.atom a) (.cat (.atom a) (.atom a))
private def ba : Expr Bool := .cat (.atom b) (.atom a)

/-- The right-hand side of (1.7), in the expression grammar. -/
def expr : Expr Bool :=
  let t := Expr.star aaa
  let c := Expr.cat ba t
  .cat (.atom a) (.cat t (.star (.cat c c)))

theorem expr_spec : expr.eval = readings := by
  have one : aaa.eval = single [a, a, a] := by
    apply GSH.ext
    intro w
    simp [aaa, Expr.eval, single, join]
  have two : ba.eval = single [b, a] := by
    apply GSH.ext
    intro w
    simp [ba, Expr.eval, single, join]
  let t := Iter aaa.eval
  let c := join ba.eval t
  change join (single [a]) (join t (Iter (join c c))) = _
  unfold c t
  rw [one, two, identity]
  rfl

/-! ## Counting the gaps -/

/-- The word a^n b a^n₁ ⋯ b a^nₜ where ns is the list [n₁, …, nₜ]. -/
def runs (n : Nat) (ns : List Nat) : Word Bool :=
  List.replicate n a ++ ns.flatMap (fun m => b :: List.replicate m a)

/-- Read the leading a of the next gap, then check the two suffixes. -/
private def next (k : Bool) (w : Word Bool) := ∃ z, w = a :: z ∧ parse k z

/-- Reading aaa before the same suffix has no effect, and a gap
of length zero or two cannot end at a b or the end of the word. -/
private theorem gap (k : Bool) (n : Nat) (w : Word Bool)
    (bound : w = [] ∨ ∃ z, w = b :: z) :
    next k (List.replicate n a ++ w) ↔ n % 3 = 1 ∧ parse k w := by
  match n with
  | 0 => rcases bound with rfl | ⟨z, rfl⟩ <;> simp [next, a, b]
  | 1 => simp [next]
  | 2 =>
    change (∃ z, a :: a :: w = a :: z ∧ parse k z) ↔ _
    simp only [List.cons.injEq, true_and, exists_eq_left', parse_step k (a :: w)]
    rcases bound with rfl | ⟨z, rfl⟩ <;> simp [step, a, b]
  | n+3 =>
    let u := List.replicate n a ++ w
    change next k (a :: a :: a :: u) ↔ _
    have reduce : next k (a :: a :: a :: u) ↔ next k u := by
      change (∃ z, a :: a :: a :: u = a :: z ∧ parse k z) ↔ _
      simp only [List.cons.injEq, true_and, exists_eq_left', parse_step k (a :: a :: u)]
      simp [step, next, a, b]
    rw [reduce, gap k n w bound, show (n+3) % 3 = n % 3 by omega]

private theorem next_runs (k : Bool) (n : Nat) (ns : List Nat) :
    next k (runs n ns) ↔ ns.length % 2 = k.toNat ∧ n % 3 = 1 ∧ ∀ m ∈ ns, m % 3 = 1 := by
  induction ns generalizing k n with
  | nil =>
    rw [runs, List.flatMap_nil, gap k _ _ (.inl rfl), parse_step]
    cases k <;> simp [step]
  | cons m ms ih =>
    change next k (List.replicate n a ++ (b :: runs m ms)) ↔ _
    rw [gap k _ _ (.inr ⟨runs m ms, rfl⟩)]
    have flip : parse k (b :: runs m ms) ↔ next (!k) (runs m ms) := by
      rw [parse_step]
      simp [step, next, a, b]
    rw [flip, ih]
    have par : (m :: ms).length % 2 = k.toNat ↔ ms.length % 2 = (!k).toNat := by
      cases k <;> simp <;> omega
    rw [par]
    simp [and_left_comm]

/-- Equivalently, every gap has length 1 modulo 3 and the number
of b's is even. Both the first and the last gaps are included. -/
theorem gaps (n : Nat) (ns : List Nat) :
    readings (runs n ns) ↔ ns.length % 2 = 0 ∧ n % 3 = 1 ∧ ∀ m ∈ ns, m % 3 = 1 := by
  change _ ↔ ns.length % 2 = false.toNat ∧ _
  rw [←next_runs]
  generalize runs n ns = w
  cases w with
  | nil => simp [readings, next, both, join, single]
  | cons x w => cases x <;> simp [readings, next, parse, read, both, join, single, a, and_comm]

theorem ababa : readings [a, b, a, b, a] := (gaps 1 [1, 1]).mpr (by simp)

/-- Every word can be written in gap form. -/
theorem decompose (w : Word Bool) :
    ∃ n ns, w = runs n ns ∧ w.count b = ns.length := by
  induction w with
  | nil => exact ⟨0, [], rfl, rfl⟩
  | cons x w ih =>
    obtain ⟨n, ns, rfl, h⟩ := ih
    cases x
    · exact ⟨n+1, ns, by simp [runs, List.replicate_succ], by simp [h, b]⟩
    · exact ⟨0, n :: ns, rfl, by simp [h, b]⟩

/-- Every accepted word has even b-count. On unary inputs only
lengths 1 modulo 3 can occur. -/
theorem counts {w : Word Bool} (h : readings w) :
    w.count b % 2 = 0 ∧ (w.count b = 0 → w.length % 3 = 1) := by
  obtain ⟨n, ns, rfl, c⟩ := decompose w
  obtain ⟨even, len, -⟩ := (gaps n ns).mp h
  rw [c]
  refine ⟨even, ?_⟩
  intro empty
  rw [List.length_eq_zero_iff.mp empty]
  simpa [runs] using len

/-- The generalized height is one. The intersection supplies the
upper bound, and its unary slice prevents height zero. -/
theorem generalized_one : AtMost 1 readings ∧ ¬ AtMost 0 readings := by
  constructor
  · have atoms : AtMost 0 D :=
      (AtMost.singleton [a, a, a]).sum ((AtMost.singleton [b]).sum (AtMost.singleton [a, b, a]))
    have endA := (AtMost.singleton [a]).up (show 0 ≤ 1 by decide)
    exact (atoms.star.cat endA).inter (endA.cat atoms.star)
  · intro h
    obtain ⟨n, stable⟩ := starFree_stable a h
    have good : readings (List.replicate (3*n+1) a) := by
      simpa [runs] using (gaps (3*n+1) []).mpr (by simp)
    have bad := (stable (3*n+1) (3*n+2) (by omega) (by omega)).mp good
    have hlen := (counts bad).2 (by simp [a, b, List.count_replicate])
    rw [List.length_replicate] at hlen
    omega

/-! ## Sparse witnesses for the ordinary lower bound -/

/-- Prepending a b is safe when the next g positions are a's. -/
private theorem sparse_prepend {g : Nat} {w : Word Bool} (hw : Sparse g w) (x : Bool)
    (clear : x = b → ∃ z, w = List.replicate g a ++ z) : Sparse g (x :: w) := by
  intro p u q eq short
  cases p with
  | cons y p =>
    simp only [List.cons_append, List.cons.injEq] at eq
    exact hw p u q eq.2 short
  | nil =>
    cases u with
    | nil => simp
    | cons y v =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      simp only [List.length_cons] at short
      cases x with
      | false =>
        simpa using hw [] v q rfl (by omega)
      | true =>
        obtain ⟨z, hz⟩ := clear rfl
        have le : v.length ≤ (List.replicate g a).length := by simp; omega
        have cut := congrArg (List.take v.length) hz
        rw [List.take_left, List.take_append_of_le_length le, List.take_replicate] at cut
        rw [cut]
        simp [a, List.count_replicate]

private theorem sparse_block {g : Nat} {w : Word Bool} (h : Sparse g w) :
    Sparse g (b :: (List.replicate g a ++ w)) := by
  have pad (n : Nat) : Sparse g (List.replicate n a ++ w) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append]
      exact sparse_prepend ih a (by simp [a, b])
  exact sparse_prepend (pad g) b (fun _ => ⟨w, rfl⟩)

/-- a (ba^(3u+1))^(2v). For u = 0 and v = 1 this is ababa. -/
def sample (u v : Nat) : Word Bool :=
  runs 1 (List.replicate (2*v) (3*u+1))

theorem sample_spec (u v : Nat) :
    readings (sample u v) ∧ Sparse (3*u+1) (sample u v) ∧ (sample u v).count b = 2*v := by
  let g := 3*u+1
  have many (k : Nat) :
      let w := runs 0 (List.replicate k g)
      Sparse g w ∧ w.count b = k := by
    induction k with
    | zero =>
      refine ⟨?_, rfl⟩
      intro p u q eq _
      change [] = p ++ u ++ q at eq
      have empty := congrArg List.length eq
      simp only [List.length_nil, List.length_append] at empty
      have : u.count true ≤ u.length := List.count_le_length
      omega
    | succ k ih =>
      let w := runs 0 (List.replicate k g)
      change Sparse g (b :: (List.replicate g a ++ w)) ∧
        (b :: (List.replicate g a ++ w)).count b = k+1
      exact ⟨sparse_block ih.1, by simp [w, ih.2, a, b, List.count_replicate]⟩
  refine ⟨(gaps _ _).mpr ?_, sparse_prepend (many (2*v)).1 a (by simp [a, b]), ?_⟩
  · simp [List.mem_replicate]
  change (a :: runs 0 (List.replicate (2*v) g)).count b = 2*v
  simp [(many (2*v)).2, a, b]

/-- The expression displayed in (1.7) is optimal without complement. -/
theorem ordinary_two :
    (∃ e : Expr Bool, e.ComplementFree ∧ e.height = 2 ∧ e.eval = readings) ∧
    (∀ e : Expr Bool, e.ComplementFree → e.eval = readings → 2 ≤ e.height) := by
  constructor
  · exact ⟨expr, by simp [expr, aaa, ba, Expr.ComplementFree], rfl, expr_spec⟩
  intro e positive eq
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨ok, sp, count⟩ := sample_spec (letters e) (letters e+1)
  unfold b at count
  rw [←eq] at ok
  obtain ⟨w, mem, one⟩ := lower_count e positive (by omega) ok (sp.shrink (by omega)) (by omega)
  rw [eq] at mem
  have even := (counts mem).1
  unfold b at even
  omega

end GSH.Examples.TwoParses
