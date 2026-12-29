module

public import GSH.Mixed.Core.Count

@[expose] public section

/-!
The directed omission and representative argument of Section 20.6.
For each orientation the evidence of a lost visit is labelled with
the slot (or pair) index in the *actual* word. The local omission
input is an array of at most I indices per lost visit. This is a
bound on items, not on the number of visits having those items.
-/
set_option autoImplicit false
namespace GSH.Counter

theorem count_by_cover {P Q : Nat → Prop} {R : Nat → Nat → Prop} {a n b m c : Nat}
    (cover : ∀ i, a ≤ i → i < a+n → P i → ∃ j, b ≤ j ∧ j < b+m ∧ Q j ∧ R i j)
    (cap : ∀ j, b ≤ j → j < b+m → Q j → cnt (fun i => P i ∧ R i j) a n ≤ c) :
    cnt P a n ≤ cnt Q b m * c := by
  let f := fun i j => mark (P i ∧ Q j ∧ R i j)
  calc
    _ ≤ sum (fun i => sum (f i) b m) a n := by
      refine sum_mono ?_
      intro i l r
      by_cases p : P i
      · obtain ⟨j,u,v,q,w⟩ := cover i l r p
        rw [mark_one p]
        exact cnt_positive (P:=fun j => P i ∧ Q j ∧ R i j) u v ⟨p,q,w⟩
      · rw [mark_zero p]; exact Nat.zero_le _
    _ = sum (fun j => sum (fun i => f i j) a n) b m := sum_swap _ _ _ _ _
    _ ≤ sum (fun j => mark (Q j)*c) b m := by
      refine sum_mono ?_
      intro j u v
      by_cases q : Q j
      · rw [mark_one q,Nat.one_mul]
        apply Nat.le_trans _ (cap _ u v q)
        exact cnt_mono (P:=fun i => P i ∧ Q j ∧ R i j) fun _ _ _ h => ⟨h.1,h.2.2⟩
      · rw [mark_zero q,Nat.zero_mul]
        exact Nat.le_of_eq (cnt_empty (P:=fun i => P i ∧ Q j ∧ R i j)
          fun _ _ _ h => q h.2.1)
    _ = _ := sum_scale _ _ _ _

/-- If every distinct pair has at least one directed omission, and
there are at most I omissions per row, then n ≤ 2I+1. The proof
counts both orientations of each unordered pair. -/
theorem directed {P : Nat → Prop} {R : Nat → Nat → Prop} {a n I : Nat}
    (complete : ∀ i j, a ≤ i → i < a+n → a ≤ j → j < a+n →
      P i → P j → i ≠ j → R i j ∨ R j i)
    (degree : ∀ i, a ≤ i → i < a+n → P i → cnt (fun j => P j ∧ R i j) a n ≤ I) :
    cnt P a n ≤ 2*I+1 := by
  let f := fun i j => mark (P i ∧ P j ∧ R i j)
  let row := fun i => sum (f i) a n
  let col := fun i => sum (fun j => f j i) a n
  have balance : sum row a n = sum col a n := sum_swap f _ _ _ _
  have bound : sum row a n ≤ cnt P a n * I := by
    unfold cnt; rw [←sum_scale]
    apply sum_mono
    intro i l r
    by_cases p : P i
    · rw [mark_one p, Nat.one_mul]
      apply Nat.le_trans _ (degree i l r p)
      exact cnt_mono (P:=fun j => P i ∧ P j ∧ R i j) fun _ _ _ h => h.2
    · rw [mark_zero p, Nat.zero_mul]
      exact Nat.le_of_eq (cnt_empty (P:=fun j => P i ∧ P j ∧ R i j)
        fun _ _ _ h => p h.1)
  have both : cnt P a n * cnt P a n ≤ cnt P a n + sum row a n + sum col a n := by
    unfold cnt; rw [←sum_scale, ←sum_plus, ←sum_plus]
    apply sum_mono
    intro i l r
    by_cases p : P i
    · rw [mark_one p,Nat.one_mul]
      have one : cnt (fun j => j=i) a n ≤ 0+1 := cnt_diameter fun x y _ _ _ h k => by
        change x=i at h
        change y=i at k
        omega
      have compare : cnt P a n ≤ cnt (fun j => j=i) a n + row i + col i := by
        dsimp only [row,col,cnt]
        rw [←sum_plus, ←sum_plus]
        apply sum_mono
        intro j u v
        by_cases q : P j
        · rw [mark_one q]
          by_cases eq : i=j
          · rw [mark_one eq.symm]; omega
          rcases complete i j l r u v p q eq with x|y
          · have z : f i j = 1 := mark_one ⟨p,q,x⟩
            omega
          · have z : f j i = 1 := mark_one ⟨q,p,y⟩
            omega
        · rw [mark_zero q]; exact Nat.zero_le _
      change cnt P a n ≤ _
      omega
    · rw [mark_zero p,Nat.zero_mul]; exact Nat.zero_le _
  by_cases small : cnt P a n = 0
  · omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < cnt P a n by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 I, ← Nat.mul_assoc]
  omega

/-- A common sign table for each orientation. For U pairs use the
earlier prediction on the later color. For single V take the *negated*
membership of the earlier color in the later table, so the direction
of the inequalities is uniform. -/
structure Evidence where
  active : Nat → Prop
  item : Nat → Nat
  skip : Nat → Nat → Option Nat
  sign : Nat → Nat → Prop

namespace Evidence
variable (E : Evidence)

def missing (I i j : Nat) : Prop := ∃ k, k < I ∧ E.skip i k = some (E.item j)

structure Checks (I a n : Nat) : Prop where
  forward : ∀ i j, a ≤ i → i < a+n → a ≤ j → j < a+n →
    E.active i → E.active j → E.item i < E.item j →
    ¬ E.missing I i j → E.sign (E.item i) (E.item j)
  backward : ∀ i j, a ≤ i → i < a+n → a ≤ j → j < a+n →
    E.active i → E.active j → E.item i < E.item j →
    ¬ E.missing I j i → ¬E.sign (E.item i) (E.item j)

def rep (a i : Nat) : Prop :=
  E.active i ∧ ∀ j, a ≤ j → j < i → E.active j → E.item j ≠ E.item i

theorem unique_rep {a i j : Nat} (l : a ≤ i) (u : a ≤ j)
    (x : E.rep a i) (y : E.rep a j) (same : E.item i = E.item j) : i = j := by
  by_cases earlier : i<j
  · exact False.elim (y.2 _ l earlier x.1 same)
  by_cases later : j<i
  · exact False.elim (x.2 _ u later y.1 same.symm)
  omega

theorem representative {a i : Nat} (l : a ≤ i) (h : E.active i) :
    ∃ j, a ≤ j ∧ j ≤ i ∧ E.rep a j ∧ E.item i = E.item j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases before : ∃ k, a ≤ k ∧ k < i ∧ E.active k ∧ E.item k = E.item i
    · obtain ⟨k,u,v,p,s⟩ := before
      obtain ⟨j,t,o,w,r⟩ := ih k v u p
      exact ⟨j,t,by omega,w,s.symm.trans r⟩
    · exact ⟨i,l,by omega,⟨h,fun k u v p s => before ⟨k,u,v,p,s⟩⟩,rfl⟩

theorem omissions (I a n i : Nat) :
    cnt (fun j => E.rep a j ∧ E.missing I i j) a n ≤ I := by
  let P := fun j => E.rep a j ∧ E.missing I i j
  let R := fun j k => E.skip i k = some (E.item j)
  have bound : cnt P a n ≤ cnt (fun _ => True) 0 I * 1 := by
    apply count_by_cover (R:=R)
    · intro j _ _ h
      obtain ⟨k,l,s⟩ := h.2
      exact ⟨k,Nat.zero_le _,by omega,True.intro,s⟩
    · intro k _ _ _
      apply cnt_diameter (D:=0)
      intro x y l o _ u v
      have eq : E.item x = E.item y := Option.some.inj (u.2.symm.trans v.2)
      have := E.unique_rep l (by omega : a ≤ y) u.1.1 v.1.1 eq
      omega
  simpa only [cnt_all (fun _ _ _ => True.intro),Nat.mul_one] using bound

theorem representatives {I a n : Nat} (ok : E.Checks I a n) :
    cnt (E.rep a) a n ≤ 2*I+1 := by
  apply directed (R:=E.missing I)
  · intro i j l r u v x y ne
    by_cases first : E.missing I i j
    · exact Or.inl first
    by_cases last : E.missing I j i
    · exact Or.inr last
    by_cases old : E.item i < E.item j
    · exact False.elim (ok.backward i j l r u v x.1 y.1 old last
        (ok.forward i j l r u v x.1 y.1 old first))
    by_cases new : E.item j < E.item i
    · exact False.elim (ok.backward j i u v l r y.1 x.1 new first
        (ok.forward j i u v l r y.1 x.1 new last))
    exact False.elim (ne (E.unique_rep l u x y (by omega)))
  · exact fun i _ _ _ => E.omissions I a n i

theorem packing {I a n D : Nat} (ok : E.Checks I a n)
    (diameter : ∀ i j, a ≤ i → i ≤ j → j < a+n → E.active i →
      E.active j → E.item i = E.item j → j ≤ i+D) :
    cnt E.active a n ≤ (2*I+1)*(D+1) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (E.representatives ok))
  apply count_by_cover (R:=fun i j => E.item i = E.item j)
  · intro i l r p
    obtain ⟨j,u,v,q,s⟩ := E.representative l p
    exact ⟨j,u,by omega,q,s⟩
  · intro j _ _ _
    exact cnt_diameter fun x y l o r p q =>
      diameter x y l o r p.1 q.1 (p.2.trans q.2.symm)

end Evidence
end GSH.Counter
