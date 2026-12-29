module

public import GSH.Reduction

@[expose] public section

/-!
The lower bound is independent of any construction hypothesis.
A height-zero expression stabilizes on the powers of any one letter.
-/
set_option autoImplicit false

namespace GSH

variable {α : Type} (a : α)

def Stable (L : Lang α) : Prop :=
  ∃ n : Nat, ∀ i j : Nat, n ≤ i → n ≤ j →
      (L (List.replicate i a) ↔ L (List.replicate j a))

theorem Stable.union {L R : Lang α} (l : Stable a L) (r : Stable a R) :
    Stable a (either L R) := by
  obtain ⟨n, hn⟩ := l
  obtain ⟨m, hm⟩ := r
  exact ⟨n+m, fun i j hi hj =>
    or_congr (hn i j (by omega) (by omega)) (hm i j (by omega) (by omega))⟩

theorem Stable.cat {L R : Lang α} (l : Stable a L) (r : Stable a R) :
    Stable a (join L R) := by
  obtain ⟨n, hn⟩ := l
  obtain ⟨m, hm⟩ := r
  have transfer : ∀ i j : Nat, n+m ≤ i → n+m ≤ j →
      join L R (List.replicate i a) → join L R (List.replicate j a) := by
    rintro i j hi hj ⟨u,v,hu,hv,eq⟩
    obtain ⟨h,he,hf⟩ := List.append_eq_replicate_iff.mp eq.symm
    rw [he] at hu
    rw [hf] at hv
    by_cases h1 : u.length < n
    · refine ⟨_,_,hu,(hm _ (j-u.length) (by omega) (by omega)).mp hv, ?_⟩
      rw [List.replicate_append_replicate, show u.length + (j-u.length) = j by omega]
    by_cases h2 : v.length < m
    · refine ⟨_,_,(hn _ (j-v.length) (by omega) (by omega)).mp hu,hv, ?_⟩
      rw [List.replicate_append_replicate, show j-v.length+v.length = j by omega]
    refine ⟨_,_,(hn _ n (by omega) (by omega)).mp hu,
                  (hm _ (j-n) (by omega) (by omega)).mp hv, ?_⟩
    rw [List.replicate_append_replicate, show n + (j-n) = j by omega]
  exact ⟨n+m, fun i j hi hj => ⟨transfer i j hi hj, transfer j i hj hi⟩⟩

theorem starFree_stable {L : Lang α} (h : AtMost 0 L) : Stable a L := by
  obtain ⟨e, he, rfl⟩ := h
  induction e with
  | empty => exact ⟨0, by intros; rfl⟩
  | eps =>
    refine ⟨1, ?_⟩
    intro i j hi hj
    change List.replicate i a = [] ↔ List.replicate j a = []
    constructor <;> intro h <;> have h' := congrArg List.length h <;>
      simp at h' <;> omega
  | atom b =>
    refine ⟨2, ?_⟩
    intro i j hi hj
    change List.replicate i a = [b] ↔ List.replicate j a = [b]
    constructor <;> intro h <;> have h' := congrArg List.length h <;>
      simp at h' <;> omega
  | sum e f ih jh =>
    change max e.height f.height ≤ 0 at he
    exact Stable.union a (ih (by omega)) (jh (by omega))
  | cat e f ih jh =>
    change max e.height f.height ≤ 0 at he
    exact Stable.cat a (ih (by omega)) (jh (by omega))
  | compl e ih =>
    obtain ⟨n, hn⟩ := ih he
    exact ⟨n,fun i j hi hj => not_congr (hn i j hi hj)⟩
  | star e _ =>
    change e.height + 1 ≤ 0 at he
    omega

def pairs : Lang α := Iter (fun w => w = [a,a])

theorem pairs_even {w : Word α} (h : pairs a w) : w.length % 2 = 0 := by
  induction h with
  | nil => rfl
  | cons e _ ih =>
    rw [e, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega

theorem pairs_mem (n : Nat) : pairs a (List.replicate (2*n) a) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [show 2*(n+1) = 2 + 2*n by omega, ← List.replicate_append_replicate]
    exact .cons rfl ih

theorem sharp : AtMost 1 (pairs a) ∧ ¬AtMost 0 (pairs a) := by
  refine ⟨(AtMost.singleton [a,a]).star, ?_⟩
  intro zeroBound
  obtain ⟨n, h⟩ := starFree_stable a zeroBound
  have bad := pairs_even a
    ((h (2*n) (2*n+1) (by omega) (by omega)).mp (pairs_mem a n))
  rw [List.length_replicate] at bad
  omega

def evenMachine : Machine Unit Bool where
  update t _ := !t
  start := true
  accepts t := t = true

theorem regular_pairs : Regular (pairs ()) := by
  refine ⟨Bool, evenMachine, ⟨[true,false], by intro q; cases q <;> simp⟩, ?_⟩
  have flip : ∀ (w : Word Unit) (b : Bool),
       w.foldl evenMachine.update b = if w.length % 2 = 0 then b else !b := by
    intro w
    induction w with
    | nil => intro b; rfl
    | cons a w ih =>
      intro b
      rw [List.foldl_cons, ih, List.length_cons]
      change (if w.length % 2 = 0 then !b else !(!b)) = _
      split <;> split <;> first | rfl | omega | simp
  apply GSH.ext
  intro w
  change pairs () w ↔ w.foldl evenMachine.update true = true
  rw [flip]
  constructor
  · intro h
    rw [ite_eq_left (pairs_even () h)]
  · intro h
    have ev : w.length % 2 = 0 := by
      by_cases h' : w.length % 2 = 0
      · exact h'
      rw [ite_eq_right h'] at h
      contradiction
    have eq : w = List.replicate (2 * (w.length / 2)) () := by
      rw [show 2 * (w.length/2) = w.length by omega]
      exact List.eq_replicate_of_mem fun _ _ => rfl
    rw [eq]
    exact pairs_mem _ _

end GSH
