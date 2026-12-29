import GSH.Synthesis.Enumerate

/-!
Unbounded search with a proof of termination. The witness in Prop is used
only by the termination argument. Execution tries successive layers and
returns the first successful candidate.
-/

set_option autoImplicit false
namespace GSH.Synthesis

variable {A B : Type}

private theorem advance {f : Nat → Option B} {n : Nat} (existsHit : ∃ i, (f i).isSome)
    (le : n ≤ existsHit.choose) (e : f n = none) : n+1 ≤ existsHit.choose := by
  have ne : n ≠ existsHit.choose := by
    intro eq
    rw [eq] at e
    have hit := existsHit.choose_spec
    simp [e] at hit
  omega

private def seek (f : Nat → Option B) (existsHit : ∃ i, (f i).isSome)
    (n : Nat) (le : n ≤ existsHit.choose) (past : ∀ i < n, f i = none) :
    {b : B // ∃ k, f k = some b ∧ ∀ j < k, f j = none} :=
  match e : f n with
  | some b => ⟨b, n, e, past⟩
  | none => seek f existsHit (n+1) (advance existsHit le e) (by
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact e
      · exact past _ lt)
termination_by existsHit.choose - n
decreasing_by
  have := advance existsHit le e
  omega

/-- A successful expression with the fewest operations for an arbitrary
decidable test that succeeds on at least one expression. -/
def findLeast (letters : List A) (ha : ∀ a, a ∈ letters) (test : Expr A → Bool)
    (witness : ∃ e, test e = true) :
    {e : Expr A // test e = true ∧ ∀ f, test f = true → operators e ≤ operators f} :=
  let run (n : Nat) := (candidates letters n).find? test
  have hit : ∃ k, (run k).isSome := by
    obtain ⟨e, he⟩ := witness
    exact ⟨operators e, List.find?_isSome.mpr
      ⟨e, (mem_candidates letters ha e _).mpr rfl, he⟩⟩
  let answer := seek run hit 0 (Nat.zero_le _) (by simp)
  ⟨answer.val, by
    obtain ⟨k, eq, earlier⟩ := answer.property
    refine ⟨List.find?_some eq, ?_⟩
    intro f hf
    have size := (mem_candidates letters ha _ _).mp (List.mem_of_find?_eq_some eq)
    rw [size]
    apply Nat.le_of_not_gt
    intro lt
    exact List.find?_eq_none.mp (earlier _ lt) f
      ((mem_candidates letters ha _ _).mpr rfl) hf⟩

end GSH.Synthesis
