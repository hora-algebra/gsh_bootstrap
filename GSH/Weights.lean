module

public import GSH.Probability
public import GSH.Codes

@[expose] public section

/-!
Polynomially bounded weights distinguishing unequal supports. We need
the implication for one missing name, even when repetitions are allowed
elsewhere. No assertion about equal supports is needed here.
-/

set_option autoImplicit false
namespace GSH.Count
variable {A : Type}

theorem unique_le_one {l : List A} (h : l.Nodup) {P : A → Prop}
    (u : ∀ a b, P a → P b → a=b) : cnt l P ≤ 1 := by
  induction l with
  | nil => simp [cnt,nil]
  | cons i l ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp h
    by_cases e : P i
    · have z : cnt l P = 0 := by
        have q : cnt l P = mass l (fun _ => 0) :=
          congr fun j hj => no fun p => n (u j i p e ▸ hj)
        simp [q,const]
      unfold cnt at *
      simp [cons,yes e,z]
    · unfold cnt at *
      rw [cons,no e,Nat.zero_add]
      exact ih h

section
variable [DecidableEq A] {K : Nat}

theorem point_count (i : A) (l : List A) (x : A → Fin K) (a : Fin K) :
    mass l (fun j => (setAt x i a j).val) =
      a.val * cnt l (·=i) + mass l (fun j => if j = i then 0 else (x j).val) := by
  unfold cnt
  rw [← mul, ← add]
  apply congr
  intro j _
  by_cases e : j=i <;> simp [setAt,ind,e]

theorem support_rare (d : Fin K) {l : List A} (h : l.Nodup) (full : ∀ i, i ∈ l)
    (u v : List A) :
    let xs := draws (List.finRange K) d l
    K * cnt xs (fun x => (∃ i ∈ u, i ∉ v) ∧
       mass u (fun j => (x j).val) = mass v (fun j => (x j).val)) ≤ xs.length := by
  intro xs
  by_cases e : ∃ i ∈ u, i ∉ v
  · obtain ⟨i,hi,ni⟩ := e
    let P (x : A → Fin K) := mass u (fun j => (x j).val) = mass v (fun j => (x j).val)
    have ub : 1 ≤ cnt u (·=i) :=
      Nat.le_trans (Nat.le_of_eq (yes (Eq.refl i)).symm) (le_mass (fun j => ind (j=i)) hi)
    have eq : cnt v (·=i) = 0 := by
      have e : cnt v (·=i) = mass v (fun _ => 0) :=
        congr fun j hj => no fun e => ni (e ▸ hj)
      simp [e,const]
    have one (x : A → Fin K) : cnt (List.finRange K) (fun a => P (setAt x i a)) ≤ 1 := by
      apply unique_le_one (fin_nd _)
      intro a b pa pb
      simp only [P,point_count,eq,Nat.mul_zero] at pa pb
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right ub (by omega))
    apply Nat.le_trans (Nat.mul_le_mul_left K (cnt_le (Q:=P) fun _ h => h.2))
    let s := List.finRange K
    let ys := draws s d (l.erase i)
    have a : mass ys (fun x => cnt s (fun b => P (setAt x i b))) ≤ ys.length := by
      apply Nat.le_trans (mono (g:=fun _ => 1) fun x _ => one x)
      simp [const]
    have p := List.perm_cons_erase (full i)
    have b : cnt xs P = mass ys (fun x => cnt s (fun v => P (setAt x i v))) := by
      unfold cnt
      rw [draws_perm s d p h,draws_cons]
      exact swap s ys (fun v x => ind (P (setAt x i v)))
    rw [b]
    apply Nat.le_trans (Nat.mul_le_mul_left K a)
    simp only [ys,xs,draws_len,s,List.length_finRange,p.length_eq,List.length_cons,Nat.pow_succ']
    exact Nat.le_refl _
  · simp [e,cnt,ind,const]

end

def weightRange (m : Nat) := (m+1)^16+1

structure Weights (A : Type) (H : Nat) where
  val : A → Nat
  lt : ∀ i, val i < H
  unique : ∀ u v : List A, u.length ≤ 8 → v.length ≤ 8 → mass u val = mass v val →
    ∀ i ∈ u, i ∈ v

theorem weights {l : List A} (full : ∀ i, i ∈ l) : Nonempty (Weights A (weightRange l.length)) := by
  classical
  obtain ⟨t,nd,_,ht⟩ := thin l
  let K := weightRange l.length
  let d : Fin K := ⟨0,Nat.zero_lt_succ _⟩
  let xs := draws (List.finRange K) d t
  let us := boundedWords l 8
  let ps := pairs us us
  let P (p : Word A × Word A) (x : A → Fin K) := (∃ i ∈ p.1, i ∉ p.2) ∧
       mass p.1 (fun j => (x j).val) = mass p.2 (fun j => (x j).val)
  have few : ps.length < K := by
    rw [pairs_len]
    have a := bounded_len l 8
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul a a)
    rw [← Nat.pow_add]
    exact Nat.lt_succ_self _
  have positive : 0 < xs.length := by
    rw [draws_len,List.length_finRange]
    exact Nat.pow_pos (Nat.zero_lt_succ _)
  have rare (p : Word A × Word A) (_ : p ∈ ps) : K * cnt xs (P p) ≤ xs.length :=
    support_rare d nd (fun i => (ht i).mpr (full i)) p.1 p.2
  obtain ⟨x,_,ok⟩ := cnt_exists_many few positive rare
  refine ⟨fun i => (x i).val,fun i => (x i).isLt,?_⟩
  intro u v a b e i hi
  exact Classical.byContradiction fun no => ok (u,v) (pairs_mem.mpr
    ⟨mem_boundedWords full a,mem_boundedWords full b⟩) ⟨⟨i,hi,no⟩,e⟩

end GSH.Count
