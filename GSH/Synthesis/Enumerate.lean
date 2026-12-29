import GSH.Language

/-!
Enumerate finite expressions by number of operators. The first argument
of `pool` bounds recursion depth. Its second argument fixes the exact
operator count in one layer of the search.
-/

set_option autoImplicit false
namespace GSH.Synthesis

variable {A : Type}

/-- Number of occurrences of union, concatenation, complement, and star. -/
def operators : Expr A → Nat
  | .empty | .eps | .atom _ => 0
  | .sum e f | .cat e f => operators e + operators f + 1
  | .compl e | .star e => operators e + 1

private def binary (us vs : List (Expr A)) : List (Expr A) :=
  us.flatMap (fun e => vs.flatMap (fun f => [.sum e f, .cat e f]))

private theorem mem_binary {us vs : List (Expr A)} {e : Expr A} :
    e ∈ binary us vs ↔ ∃ u ∈ us, ∃ v ∈ vs, e = .sum u v ∨ e = .cat u v := by
  simp [binary]

variable (letters : List A)

private def leaves := Expr.empty :: Expr.eps :: letters.map Expr.atom

private def pool : Nat → Nat → List (Expr A)
  | _, 0 => leaves letters
  | 0, _+1 => []
  | n+1, k+1 =>
    let prev := pool n k
    prev.map Expr.star ++ prev.map Expr.compl ++
      (List.range (k+1)).flatMap (fun i => binary (pool n i) (pool n (k-i)))

def candidates (k : Nat) : List (Expr A) := pool letters k k

private theorem mem_leaves {e : Expr A} (h : e ∈ leaves letters) : operators e = 0 := by
  simp only [leaves, List.mem_cons, List.mem_map] at h
  rcases h with rfl | rfl | ⟨_, _, rfl⟩ <;> rfl

private theorem count {e : Expr A} {n k : Nat} (h : e ∈ pool letters n k) :
    operators e = k := by
  induction n generalizing e k with
  | zero =>
    cases k with
    | zero => exact mem_leaves _ h
    | succ k => simp [pool] at h
  | succ n ih =>
    cases k with
    | zero => exact mem_leaves _ h
    | succ k =>
      simp only [pool, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_range, mem_binary] at h
      rcases h with (⟨u, p, rfl⟩ | ⟨u, p, rfl⟩) | ⟨i, lt, u, p, v, q, e⟩
      · rw [operators, ih p]
      · rw [operators, ih p]
      · rcases e with rfl | rfl <;> rw [operators, ih p, ih q] <;> omega

private theorem listed (ha : ∀ a, a ∈ letters) (e : Expr A) {n : Nat}
    (ok : operators e ≤ n) : e ∈ pool letters n (operators e) := by
  induction e generalizing n with
  | empty => simp [pool, operators, leaves]
  | eps => simp [pool, operators, leaves]
  | atom a => simp [pool, operators, leaves, ha]
  | star e ih =>
    rw [operators] at ok ⊢
    cases n with
    | zero => omega
    | succ n =>
      rw [pool]
      exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inl (List.mem_map_of_mem (ih (n := n) (by omega))))))
  | compl e ih =>
    rw [operators] at ok ⊢
    cases n with
    | zero => omega
    | succ n =>
      rw [pool]
      exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inr (List.mem_map_of_mem (ih (n := n) (by omega))))))
  | sum e f ih jh | cat e f ih jh =>
    rw [operators] at ok ⊢
    cases n with
    | zero => omega
    | succ n =>
      rw [pool]
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨operators e, List.mem_range.mpr (by omega), ?_⟩))
      rw [Nat.add_sub_cancel_left]
      exact mem_binary.mpr ⟨e, ih (by omega), f, jh (by omega), by simp⟩

theorem mem_candidates (ha : ∀ a, a ∈ letters) (e : Expr A) (k : Nat) :
    e ∈ candidates letters k ↔ operators e = k :=
  ⟨fun h => count _ h, by rintro rfl; exact listed letters ha e (Nat.le_refl _)⟩

end GSH.Synthesis
