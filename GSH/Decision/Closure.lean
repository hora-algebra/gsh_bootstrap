module

public import GSH.Decision.Growth

@[expose] public section

set_option autoImplicit false
namespace GSH.Decision
variable {A Q : Type} {states : List Q} {alphabet : List A}
  {C : Machine A Q} {f g : Q → Q} {m n i j : Nat}

variable {fs : List (Q → Q)}

structure Made (C : Machine A Q) (fs : List (Q → Q)) : Prop where
  initial : id ∈ fs
  truthful : ∀ g ∈ fs, ∃ w, move C w = g
  distinct : fs.Nodup

theorem Made.more (h : Made C fs) (hg : g ∈ successors C alphabet fs) (fresh : g ∉ fs) :
    Made C (g::fs) := by
  obtain ⟨f,hf,a,_,rfl⟩ := mem_succ.mp hg
  refine ⟨.tail _ h.initial,?_,List.nodup_cons.mpr ⟨fresh,h.distinct⟩⟩
  intro g u
  rcases List.mem_cons.mp u with rfl|old
  · obtain ⟨w,rfl⟩ := h.truthful f hf
    exact ⟨a::w,rfl⟩
  exact h.truthful _ old

theorem Made.all (h : Made C fs) (letters : ∀ a, a ∈ alphabet)
    (closed : ∀ g ∈ successors C alphabet fs, g ∈ fs) (w : Word A) :
    move C w ∈ fs := by
  induction w with
  | nil => exact h.initial
  | cons a w ih => exact closed _ (mem_succ.mpr ⟨_,ih,a,letters _,rfl⟩)

variable [DecidableEq Q]

theorem collect_iff (full : ∀ q, q ∈ states) (letters : ∀ a, a ∈ alphabet)
    (h : Made C fs) (fuel : states.length^states.length < n+fs.length) :
    g ∈ collect C alphabet states n fs ↔ ∃ w, move C w=g := by
  induction n generalizing fs with
  | zero => have := bound full h.distinct; omega
  | succ n ih =>
    rw [collect]
    cases step : (successors C alphabet fs).find? (fresh states fs) with
    | none =>
      have closed : ∀ u ∈ successors C alphabet fs, u ∈ fs := by
        intro u hu
        apply Classical.byContradiction
        intro out
        exact (List.find?_eq_none.mp step u hu) ((fresh_iff full).mpr out)
      exact ⟨h.truthful _, fun ⟨w,eq⟩ => eq ▸ h.all letters closed w⟩
    | some u =>
      have add := h.more (List.mem_of_find?_eq_some step)
        ((fresh_iff full).mp (List.find?_some step))
      exact ih add (by simp;omega)

theorem transitions_iff (full : ∀ q, q ∈ states) (letters : ∀ a, a ∈ alphabet) :
    g ∈ transitions C alphabet states ↔ ∃ w, move C w=g := by
  have h : Made C [id] := by
    refine ⟨.head _,?_,by simp⟩
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact ⟨[],rfl⟩
  exact collect_iff full letters h (Nat.lt_succ_self _)

end GSH.Decision
