import GSH.Synthesis.Subset

/-!
For every possible cut with a good prefix, run a fresh copy of the
suffix automaton. The tracked subset collects their current states.
-/

set_option autoImplicit false
namespace GSH.Synthesis.DFA

variable {A : Type} {D : DFA A}
variable {K : Lang A} {w : Word A} {s : D.Mask}

def Active (D : DFA A) (K : Lang A) (w : Word A) (s : D.Mask) : Prop :=
  ∀ q, s q = true ↔ ∃ x y, K x ∧ q = D.run y ∧ w = x ++ y

theorem initial {flag : Bool} (h : flag = true ↔ K []) :
    D.Active K [] (D.add (fun _ => false) flag) := by
  intro q
  simp [add_iff, h, run, Machine.run, machine]

theorem Active.test (h : D.Active K w s) :
    D.test s = true ↔ join K D.lang w := by
  rw [test_iff]
  constructor
  · rintro ⟨q, sq, yes⟩
    obtain ⟨x, y, k, rfl, split⟩ := (h q).mp sq
    exact ⟨x, y, k, yes, split⟩
  · rintro ⟨x, y, k, yes, split⟩
    exact ⟨D.run y, (h _).mpr ⟨x, y, k, rfl, split⟩, yes⟩

private theorem split_last {a : A} {x y : Word A}
    (ne : y ≠ []) (e : w ++ [a] = x ++ y) :
    ∃ t, y = t ++ [a] ∧ w = x ++ t := by
  induction y using right_induction with
  | nil => exact (ne rfl).elim
  | snoc u b _ =>
    rw [← List.append_assoc] at e
    have last : [a] = [b] := List.append_inj_right e (by
      have sizes := congrArg List.length e
      simp only [List.length_append, List.length_cons, List.length_nil] at sizes ⊢
      omega)
    rw [← last] at e
    exact ⟨u, by rw [last], List.append_cancel_right e⟩

theorem Active.advance (h : D.Active K w s) (a : A) (q : D.Q) :
    D.push s a q = true ↔
      ∃ x y, K x ∧ q = D.run y ∧ w ++ [a] = x ++ y ∧ y ≠ [] := by
  rw [push_iff]
  constructor
  · rintro ⟨p, sp, rfl⟩
    obtain ⟨x, y, k, rfl, e⟩ := (h p).mp sp
    exact ⟨x, y ++ [a], k, (D.run_snoc _ _).symm, by rw [e, List.append_assoc],
      List.append_ne_nil_of_right_ne_nil _ (by simp)⟩
  · rintro ⟨x, y, k, rfl, e, ne⟩
    obtain ⟨t, rfl, wt⟩ := split_last ne e
    exact ⟨D.run t, (h _).mpr ⟨x, t, k, rfl, wt⟩, (D.run_snoc _ _).symm⟩

theorem Active.next (h : D.Active K w s) (a : A) {flag : Bool}
    (f : flag = true ↔ K (w ++ [a])) :
    D.Active K (w ++ [a]) (D.add (D.push s a) flag) := by
  intro q
  rw [add_iff, h.advance, f]
  constructor
  · rintro (⟨x, y, k, rfl, e, _⟩ | ⟨k, rfl⟩)
    · exact ⟨x, y, k, rfl, e⟩
    · exact ⟨_, [], k, rfl, (List.append_nil _).symm⟩
  · rintro ⟨x, y, k, rfl, e⟩
    by_cases ne : y = []
    · subst y
      rw [List.append_nil] at e
      exact .inr ⟨e.symm ▸ k, rfl⟩
    · exact .inl ⟨x, y, k, rfl, e, ne⟩

private theorem final_factor {L : Lang A} (iter : Iter L w) (ne : w ≠ []) :
    ∃ x y, Iter L x ∧ L y ∧ w = x ++ y ∧ y ≠ [] := by
  induction iter with
  | nil => exact (ne rfl).elim
  | @cons u v hu hv ih =>
    by_cases endNow : v = []
    · subst v
      rw [List.append_nil] at ne ⊢
      exact ⟨[], u, .nil, hu, rfl, ne⟩
    · obtain ⟨x, y, p, q, rfl, last⟩ := ih endNow
      exact ⟨u ++ x, y, .cons hu p, q, (List.append_assoc _ _ _).symm, last⟩

theorem Active.star (h : D.Active (Iter D.lang) w s) (a : A) :
    D.test (D.push s a) = true ↔ Iter D.lang (w ++ [a]) := by
  rw [test_iff]
  constructor
  · rintro ⟨q, sq, yes⟩
    obtain ⟨x, y, k, rfl, e, _⟩ := (h.advance a q).mp sq
    rw [e]
    apply k.append
    simpa only [List.append_nil] using (Iter.cons (L := D.lang) (p := y) yes .nil)
  · intro it
    obtain ⟨x, y, k, good, e, ne⟩ :=
      final_factor it (List.append_ne_nil_of_right_ne_nil _ (by simp))
    exact ⟨D.run y, (h.advance _ _).mpr ⟨x, y, k, rfl, e, ne⟩, good⟩

end GSH.Synthesis.DFA
