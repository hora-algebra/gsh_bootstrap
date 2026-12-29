module

public import GSH.Counting
public import GSH.Reduction

@[expose] public section

set_option autoImplicit false
namespace GSH.Decision
variable {A Q : Type} {states : List Q} {alphabet : List A}
  {C : Machine A Q} {f g : Q → Q} {m n i j : Nat}

/-- A counting bound only. The algorithm never constructs this list. -/
def tuples (states : List Q) : Nat → List (List Q)
  | 0 => [[]]
  | n+1 => states.flatMap fun q => (tuples states n).map (List.cons q)

theorem tuple_count (states : List Q) (n : Nat) :
    (tuples states n).length = states.length^n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    simp only [tuples, List.length_flatMap, List.length_map, ih,
      List.map_const', List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

theorem tables (full : ∀ x, x ∈ states) (l : List Q) (f : Q → Q) :
    l.map f ∈ tuples states l.length := by
  induction l with
  | nil => exact .head _
  | cons x l ih =>
    exact List.mem_flatMap.mpr ⟨f x, full _, List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem bound (full : ∀ x, x ∈ states) {fs : List (Q → Q)} (nd : fs.Nodup) :
    fs.length ≤ states.length^states.length := by
  have distinct : (fs.map fun f => states.map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    apply (List.nodup_iff_pairwise_ne.mp nd).imp
    exact fun {a b} h eq => h (funext fun x => List.map_inj_left.mp eq x (full x))
  have card := Count.nodup_le (l:=tuples states states.length) distinct (by
    intro t k
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp k
    exact tables full _ _)
  simpa only [List.length_map,tuple_count] using card

theorem collision (full : ∀ x, x ∈ states) (F : Nat → Q) :
    ∃ i j, i<j ∧ j≤states.length ∧ F i=F j := by
  by_cases h : ∃ i j, i<j ∧ j≤states.length ∧ F i=F j
  · exact h
  have nd : ((List.range (states.length+1)).map F).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    apply (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem
    intro i j hi hj ne eq
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    by_cases lt : i<j
    · exact h ⟨i,j,lt,by omega,eq⟩
    exact h ⟨j,i,by omega,by omega,eq.symm⟩
  have le := Count.nodup_le (l:=states) nd (fun q _ => full q)
  simp at le
  omega

end GSH.Decision
