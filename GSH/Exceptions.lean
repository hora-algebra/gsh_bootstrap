module

public import GSH.Replay

@[expose] public section

/-!
A prescribed center sacrifices at most two candidate indices.
The same estimate suffices for a prescribed initial part followed
by a threshold comparison at one specified level.
-/

set_option autoImplicit false
namespace GSH.Trial
variable {A : Type} {j n k : Nat} {v u : Tape A n}

structure Exception (A : Type) (n : Nat) where
  limit : Nat
  data : Tape A n

namespace Exception
variable {e : Exception A n}

def hits (e : Exception A n) (j : Nat) (u : Tape A n) : Prop :=
  j ≤ e.limit ∧ ∀ i : Fin n, i.val < e.limit → u i=e.data i

def differs (e : Exception A n) (v : Tape A n) (h : Nat) : Prop :=
  h=e.limit ∨ ∃ i : Fin n, i.val=h ∧ v i ≠ e.data i

noncomputable def first (e : Exception A n) (v : Tape A n) :=
  (stop_exists (e.differs v) (Nat.zero_le n)).choose

theorem first_spec (e : Exception A n) (v : Tape A n) :
    Stop n (e.differs v) 0 (e.first v) :=
  (stop_exists (e.differs v) (Nat.zero_le n)).choose_spec

/-- At an affected trial, the first disagreement with the requested
prefix, or the prefix length itself, must be one of its first two slots. -/
theorem first_at (d : Changed v u j k) (h : e.hits j u) :
    e.first v=j ∨ e.first v=j+1 := by
  have s := e.first_spec v
  obtain ⟨i,a,f⟩ := d.first
  have y := h.1
  have t : j ≤ e.first v := by
    apply Classical.byContradiction
    intro no
    have w : e.first v < j := by omega
    rcases s.endOrMem with r|r|⟨l,z,b⟩
    · omega
    · omega
    · have ne : v l ≠ u l := fun eq => b (eq.trans (h.2 l (by omega)))
      have l := d.only l ne
      have := d.order
      simp [slots] at l
      omega
  have z : e.first v ≤ i.val := by
    apply Classical.byContradiction
    intro no
    by_cases b : e.limit ≤ i.val
    · exact s.none e.limit (Nat.zero_le _) (by omega) (.inl rfl)
    · have q : v i ≠ e.data i := fun eq => f (eq.trans (h.2 i (by omega)).symm)
      exact s.none i.val (Nat.zero_le _) (by omega) (.inr ⟨i,rfl,q⟩)
  omega

noncomputable def exclusions (v : Tape A n) (l : List (Exception A n)) :=
  l.flatMap fun e => [e.first v,e.first v-1]

theorem length (v : Tape A n) (l : List (Exception A n)) :
    (exclusions v l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    simp only [exclusions,List.flatMap_cons,List.length_append,List.length_cons,
      List.length_nil] at *
    omega

theorem excluded {l : List (Exception A n)} (d : Changed v u j k)
    (h : e.hits j u) (he : e ∈ l) : j ∈ exclusions v l := by
  refine List.mem_flatMap.mpr ⟨e,he,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  have := first_at d h
  omega

def singleton (v : Tape A n) : Exception A n := ⟨n,v⟩

theorem single_hit (v : Tape A n) (le : j ≤ n) : (singleton v).hits j v :=
  ⟨le,fun _ _ => rfl⟩

end Exception
end GSH.Trial
