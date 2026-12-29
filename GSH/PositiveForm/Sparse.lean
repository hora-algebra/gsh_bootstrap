import GSH.PositiveForm.Expressions

/-!
For a complement-free expression of star height at most one, a sufficiently
long word with the marked letters far apart allows deletion of a single
marked letter together with some unmarked letters. This is an obstruction
to expressing parity by finite unions of single positive sides.
-/

set_option autoImplicit false
namespace GSH.PositiveForm

/-- Each factor of length at most g contains at most one true letter. -/
def Sparse (g : Nat) (w : Word Bool) : Prop :=
  ∀ p u q : Word Bool, w = p ++ u ++ q → u.length ≤ g → u.count true ≤ 1

namespace Sparse

variable {g b : Nat} {s t w : Word Bool}

theorem shrink (h : Sparse g w) (le : b ≤ g) : Sparse b w :=
  fun p u q eq short => h p u q eq (Nat.le_trans short le)

theorem left (h : Sparse g (s ++ t)) : Sparse g s := by
  intro p u q eq
  exact h p u (q ++ t) (by rw [eq, List.append_assoc])

theorem right (h : Sparse g (s ++ t)) : Sparse g t := by
  intro p u q eq
  exact h (s ++ p) u q (by rw [eq]; simp only [List.append_assoc])

theorem small (h : Sparse g w) (le : w.length ≤ g) : w.count true ≤ 1 :=
  h [] w [] (by simp) le

private theorem prepend (a : Bool) (h : Sparse g w)
    (initial : ∀ u v : Word Bool, a :: w = u ++ v → u.length ≤ g → u.count true ≤ 1) :
    Sparse g (a :: w) := by
  intro p u q eq le
  cases p with
  | nil => exact initial u q eq le
  | cons c p =>
    simp only [List.cons_append, List.cons.injEq] at eq
    exact h p u q eq.2 le

private theorem pad (h : Sparse g w) (n : Nat) :
    Sparse g (List.replicate n false ++ w) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    apply prepend false ih
    intro u v eq le
    cases u with
    | nil => simp
    | cons c u =>
      simp only [List.cons_append, List.cons.injEq] at eq
      have one := ih [] u v eq.2 (by simp only [List.length_cons] at le; omega)
      rw [← eq.1]
      simpa [List.count_cons] using one

private theorem block (h : Sparse g w) :
    Sparse g (true :: (List.replicate g false ++ w)) := by
  apply prepend true (pad h g)
  intro u v eq le
  cases u with
  | nil => simp
  | cons c u =>
    simp only [List.cons_append, List.cons.injEq] at eq
    simp only [List.length_cons] at le
    have sub : u.length ≤ (List.replicate g false).length := by
      rw [List.length_replicate]
      omega
    have cut := congrArg (List.take u.length) eq.2
    rw [List.take_left, List.take_append_of_le_length sub, List.take_replicate] at cut
    have empty : u.count true = 0 := by
      rw [← cut]
      simp [List.count_replicate]
    rw [← eq.1]
    simp [empty]

theorem many (g n : Nat) : ∃ w, Sparse g w ∧ w.count true = n := by
  induction n with
  | zero =>
    refine ⟨[], ?_, rfl⟩
    intro p u q eq _
    have h := congrArg List.length eq
    simp only [List.length_nil, List.length_append] at h
    have ub : u.count true ≤ u.length := List.count_le_length
    omega
  | succ n ih =>
    obtain ⟨w, h, e⟩ := ih
    exact ⟨_, block h, by simp [List.count_replicate, e]⟩

end Sparse

/-- Number of letter leaves. For complement-free expressions it bounds
the length of every word produced by a star-free subexpression. -/
def letters : Expr Bool → Nat
  | .empty | .eps => 0
  | .atom _ => 1
  | .cat e f | .sum e f => letters e + letters f
  | .star e | .compl e => letters e

private theorem finite_length (e : Expr Bool) (pos : e.ComplementFree)
    (h : e.height = 0) {w : Word Bool} (hw : e.eval w) : w.length ≤ letters e := by
  induction e generalizing w with
  | empty => exact (show False from hw).elim
  | eps => rw [show w = [] from hw]; exact Nat.le_refl _
  | atom a => rw [show w = [a] from hw]; exact Nat.le_refl _
  | compl _ _ => exact (show False from pos).elim
  | star a _ => simp [Expr.height] at h
  | sum e f le lf =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    rw [letters]
    rcases hw with h | h
    · exact Nat.le_trans (le pos.1 (by omega) h) (Nat.le_add_right _ _)
    · exact Nat.le_trans (lf pos.2 (by omega) h) (Nat.le_add_left _ _)
  | cat e f le lf =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    obtain ⟨u,v,hu,hv,rfl⟩ := hw
    rw [letters,List.length_append]
    exact Nat.add_le_add (le pos.1 (by omega) hu) (lf pos.2 (by omega) hv)

private theorem drop_factor {g : Nat} {L : Lang Bool}
    (bound : ∀ w, L w → w.length ≤ g) {w : Word Bool} (hw : Iter L w)
    (h : Sparse g w) (nonzero : 0 < w.count true) :
    ∃ v, Iter L v ∧ v.count true + 1 = w.count true := by
  induction hw with
  | nil => simp at nonzero
  | @cons p w hp hw ih =>
    have low := h.left.small (bound p hp)
    rw [List.count_append] at nonzero ⊢
    by_cases hz : p.count true = 0
    · obtain ⟨v,hv,eq⟩ := ih h.right (by omega)
      exact ⟨_, .cons hp hv, by rw [List.count_append]; omega⟩
    · exact ⟨w,hw,by omega⟩

theorem lower_count (e : Expr Bool) (pos : e.ComplementFree) (h : e.height ≤ 1)
    {w : Word Bool} (hw : e.eval w) (sp : Sparse (letters e) w)
    (large : letters e < w.count true) :
    ∃ v, e.eval v ∧ v.count true + 1 = w.count true := by
  induction e generalizing w with
  | empty => exact (show False from hw).elim
  | eps => simp [letters, show w = [] from hw] at large
  | atom a =>
    have lt : w.length < w.count true := by
      rw [show w = [a] from hw] at large ⊢
      exact large
    exact (Nat.not_lt_of_ge List.count_le_length lt).elim
  | compl _ _ => exact (show False from pos).elim
  | star e _ =>
    simp only [Expr.height] at h
    exact drop_factor (g := letters e) (L := e.eval)
      (fun _ he => finite_length e pos (by omega) he) hw sp (Nat.zero_lt_of_lt large)
  | sum e f le lf =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    rw [letters] at large sp
    rcases hw with he | hf
    · obtain ⟨v,hv,eq⟩ := le pos.1 (by omega) he (sp.shrink (by omega)) (by omega)
      exact ⟨v, Or.inl hv, eq⟩
    · obtain ⟨v,hv,eq⟩ := lf pos.2 (by omega) hf (sp.shrink (by omega)) (by omega)
      exact ⟨v, Or.inr hv, eq⟩
  | cat e f le lf =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    rw [letters] at large sp
    obtain ⟨u,v,hu,hv,rfl⟩ := hw
    rw [List.count_append] at large ⊢
    by_cases many : letters e < u.count true
    · obtain ⟨a,ha,eq⟩ := le pos.1 (by omega) hu (sp.left.shrink (by omega)) many
      exact ⟨a ++ v, ⟨a,v,ha,hv,rfl⟩, by rw [List.count_append]; omega⟩
    · obtain ⟨a,ha,eq⟩ := lf pos.2 (by omega) hv (sp.right.shrink (by omega)) (by omega)
      exact ⟨u ++ a, ⟨u,a,hu,ha,rfl⟩, by rw [List.count_append]; omega⟩

end GSH.PositiveForm
