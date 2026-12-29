module

public import GSH.Weights

@[expose] public section

/-!
The trial lemma uses zero-based indices. k = n encodes no further
stopping point. The extra two possible altered positions then disappear.
A summary is a small integer, and the complete sets of possible changes
of that integer can be chosen independently of the original word.
-/

set_option autoImplicit false
namespace GSH.Trial
open Count
variable {A : Type} {n H j k : Nat}

abbrev Tape (A : Type) (n : Nat) := Fin n → A
abbrev Key (A : Type) (n : Nat) := Fin n × A
abbrev Wt (A : Type) (n H : Nat) := Weights (Key A n) H

def slots (j k : Nat) := [j,j+1,k+1,k+2]

structure Changed (v v' : Tape A n) (j k : Nat) : Prop where
  order : j ≤ k
  first : ∃ i, (i.val = j ∨ i.val = j+1) ∧ v i ≠ v' i
  only : ∀ i, v i ≠ v' i → i.val ∈ slots j k

def positions (n j k : Nat) :=
  (List.finRange n).filter (fun i => i.val ∈ slots j k)

theorem positions_mem (i : Fin n) : i ∈ positions n j k ↔ i.val ∈ slots j k := by
  simp [positions,fin_mem]

theorem positions_le (n j k : Nat) : (positions n j k).length ≤ 4 := by
  have a : (positions n j k).Nodup :=
    List.Pairwise.filter _ (fin_nd n)
  have b := nd_map (fun i l : Fin n => @Fin.ext n i l) a
  have e : ∀ i ∈ (positions n j k).map Fin.val, i ∈ slots j k := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (positions_mem _).mp hj
  simpa [slots] using nodup_le b e

def names (v : Tape A n) (j k : Nat) : List (Key A n) :=
  (positions n j k).map (fun i => (i,v i))

theorem names_len (v : Tape A n) (j k : Nat) : (names v j k).length ≤ 4 := by
  simpa only [names,List.length_map] using positions_le n j k

theorem name_mem (v : Tape A n) (i : Fin n) (a : A) :
    (i,a) ∈ names v j k ↔ i.val ∈ slots j k ∧ v i = a := by
  simp [names,positions_mem,and_left_comm]

def total (W : Wt A n H) (v : Tape A n) : Nat :=
  mass (List.finRange n) (fun i => W.val (i,v i))

theorem total_le (W : Wt A n H) (v : Tape A n) : total W v ≤ n*H := by
  unfold total
  have e := mono (l:=List.finRange n) (f:=fun i => W.val (i,v i)) (g:=fun _ => H)
    (fun i _ => Nat.le_of_lt (W.lt (i,v i)))
  rw [const,List.length_finRange] at e
  exact e

theorem change_eq (W : Wt A n H) {v u : Tape A n} (h : Changed v u j k) :
    (total W u : Int) - total W v =
    (mass (names u j k) W.val : Int) - mass (names v j k) W.val := by
  let p : Fin n → Bool := fun i => i.val ∈ slots j k
  let q := (List.finRange n).filter (fun i => !p i)
  have fact (a : Tape A n) :
      total W a = mass (names a j k) W.val + mass q (fun i => W.val (i,a i)) := by
    unfold total names
    rw [← perm (List.filter_append_perm p (List.finRange n)),append,map]
    rfl
  have e : mass q (fun i => W.val (i,u i)) = mass q (fun i => W.val (i,v i)) := by
    apply Count.congr
    intro i hi
    have z : i.val ∉ slots j k := by
      simpa [p] using (List.mem_filter.mp hi).2
    have vu : v i=u i := Classical.byContradiction fun d => z (h.only i d)
    rw [vu]
  rw [fact u,fact v,e]
  omega

/-- Differences of the summaries at trials with separated first changes
cannot agree. This also compares changes at two different original words. -/
theorem change_sep (W : Wt A n H) {v u v' u' : Tape A n} {j' k' : Nat}
    (h : Changed v u j k) (h' : Changed v' u' j' k') (b : j+1 < j') :
    (total W u : Int) - total W v ≠ (total W u' : Int) - total W v' := by
  rw [change_eq W h,change_eq W h']
  intro e
  have a : mass (names u j k ++ names v' j' k') W.val =
      mass (names v j k ++ names u' j' k') W.val := by
    rw [append,append]
    omega
  obtain ⟨i,ij,d⟩ := h.first
  have len (a b : Tape A n) (j k j' k' : Nat) :
      (names a j k ++ names b j' k').length ≤ 8 := by
    rw [List.length_append]
    exact Nat.add_le_add (names_len a j k) (names_len b j' k')
  have r := W.unique _ _ (len _ _ _ _ _ _) (len _ _ _ _ _ _) a (i,u i)
  have z := r (List.mem_append.mpr (.inl ((name_mem _ _ _).mpr ⟨h.only i d,rfl⟩)))
  rcases List.mem_append.mp z with p|p
  · exact d ((name_mem _ _ _).mp p).2
  · have := h'.order
    have z := ((name_mem _ _ _).mp p).1
    simp [slots] at z
    omega

end GSH.Trial

namespace GSH.Trial
open Count
variable {A : Type} {n H j k : Nat}

/-- Uniform local requests on a coloring. The first index is a center,
the second a candidate trial, the third a possible later stop. -/
structure Requests (Z I : Type) (D : Nat) where
  cells : Z → Nat → Nat → List I
  size : ∀ z j k, (cells z j k).length ≤ D
  apart : ∀ z j k j' k', j+1<j' → ∀ i ∈ cells z j k, i ∉ cells z j' k'

variable (W : Wt A n H) (as : List A) (a : A)

def partials (j k : Nat) : List Nat :=
  (draws as a (positions n j k)).map fun v => mass (names v j k) W.val

theorem partials_len (j k : Nat) : (partials W as a j k).length ≤ (as.length+1)^4 := by
  rw [partials,List.length_map,draws_len]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (positions_le _ _ _))

theorem partials_mem (hf : ∀ i, i ∈ as) (j k : Nat) (v : Tape A n) :
    mass (names v j k) W.val ∈ partials W as a j k := by
  obtain ⟨u,hu,e⟩ := draws_mem as a (positions n j k) v (fun i => hf _)
  apply List.mem_map.mpr
  refine ⟨u,hu,?_⟩
  unfold names
  rw [Count.map,Count.map]
  exact Count.congr fun i hi => by rw [e i hi]

def hit (z : Nat) (j k : Nat) (i : Int) :=
  ∃ v u : Tape A n, Changed v u j k ∧ i = (z : Int) + (total W u - (total W v : Int))

open Classical in
noncomputable def cells (z : Nat) (j k : Nat) : List Int :=
  let l := partials W as a j k
  ((pairs l l).map (fun p => (z : Int) + (p.1 - (p.2 : Int)))).filter
     fun i => decide (hit W z j k i)

theorem cells_size (z j k : Nat) : (cells W as a z j k).length ≤ (as.length+1)^8 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_map,pairs_len]
  have h := partials_len W as a j k
  rw [show 8=4+4 by decide, Nat.pow_add]
  exact Nat.mul_le_mul h h

theorem cells_cover (hf : ∀ i, i ∈ as) {v u : Tape A n} (e : Changed v u j k) :
    (total W u : Int) ∈ cells W as a (total W v) j k := by
  classical
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true ⟨v,u,e,by omega⟩⟩
  apply List.mem_map.mpr
  refine ⟨(mass (names u j k) W.val,mass (names v j k) W.val),
    pairs_mem.mpr ⟨partials_mem W as a hf j k u,partials_mem W as a hf j k v⟩,?_⟩
  simp only
  have := change_eq W e
  omega

theorem cells_apart (z j k j' k' : Nat) (b : j+1 < j') (i : Int)
    (h : i ∈ cells W as a z j k) (h' : i ∈ cells W as a z j' k') : False := by
  classical
  obtain ⟨v,u,e,q⟩ := of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨v',u',e',q'⟩ := of_decide_eq_true (List.mem_filter.mp h').2
  exact change_sep W e e' b (by omega)

noncomputable def requests :
    Requests (Fin (n*H+1)) Int ((as.length+1)^8) where
  cells z := cells W as a z.val
  size z := cells_size W as a z.val
  apart z := cells_apart W as a z.val

end GSH.Trial
