module

public import GSH.Mixed.Raw
public import GSH.Mixed.Cover

@[expose] public section

/-!
Enumeration by raw starting position, possible because two active
supports starting at the same letter agree by Fine–Wilf. The count
conditions put every active support strictly above the overlap bound.
-/
set_option autoImplicit false
namespace GSH.Mixed.Raw
open GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section
variable {α : Type} {g : RawScale} (R : Raw α g) (w : Word α)

theorem enumeration (n : Nat) : ∃ l : List Barrier,
    (∀ b, b ∈ l ↔ R.Active w b ∧ b.lo<n) ∧ l.Pairwise (Barrier.Ordered g) := by
  induction n with
  | zero => exact ⟨[],by simp,by simp⟩
  | succ n ih =>
    obtain ⟨xs,members,ordered⟩ := ih
    by_cases existsHere : ∃ b, R.Active w b ∧ b.lo=n
    · obtain ⟨b,active,place⟩ := existsHere
      refine ⟨xs++[b],?_,?_⟩
      · intro a
        rw [List.mem_append,List.mem_singleton,members]
        constructor
        · rintro (⟨actual,short⟩|rfl)
          · exact ⟨actual,by omega⟩
          · exact ⟨active,by omega⟩
        · rintro ⟨test,le⟩
          by_cases old : a.lo<n
          · exact Or.inl ⟨test,old⟩
          · exact Or.inr (test.same_start active (by omega))
      · apply List.pairwise_append.mpr
        refine ⟨ordered,by simp,?_⟩
        intro a member b' eq
        rw [List.mem_singleton] at eq
        subst b'
        obtain ⟨test,short⟩ := (members a).mp member
        exact test.ordered active (by omega)
    · refine ⟨xs,?_,ordered⟩
      intro a
      rw [members]
      have no : R.Active w a → a.lo ≠ n := fun h e => existsHere ⟨a,h,e⟩
      constructor
      · rintro ⟨h,small⟩
        exact ⟨h,by omega⟩
      · rintro ⟨h,small⟩
        exact ⟨h,by have := no h; omega⟩

theorem exists_layout : ∃ W : Layout g w.length,
    ∀ b, b ∈ W.barriers ↔ R.Active w b := by
  obtain ⟨xs,members,ordered⟩ := R.enumeration w (w.length+1)
  refine ⟨⟨xs,fun b member => ((members b).mp member).1.sized,ordered⟩,?_⟩
  intro b
  change b ∈ xs ↔ _
  rw [members]
  refine ⟨And.left,?_⟩
  intro active
  have := active.sized.thick
  have := active.sized.within
  exact ⟨active,by omega⟩

def layout : Layout g w.length := (R.exists_layout w).choose

theorem mem (b : Barrier) : b ∈ (R.layout w).barriers ↔ R.Active w b :=
  (R.exists_layout w).choose_spec b

theorem circuit : (R.layout w).Route 0 0 := (R.layout w).cover
end
end GSH.Mixed.Raw
