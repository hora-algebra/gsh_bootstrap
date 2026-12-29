module

public import GSH.Intervals

@[expose] public section

/-!
Lemma 4.1. An instruction table for all input vectors, all stopping
sets, every prescribed pair of observer values and any bounded list of
forbidden trial indices. Indices here start at zero.
-/

set_option autoImplicit false
namespace GSH.Trial
open Count
variable {Z I C A : Type} {n b M w j k a D : Nat}

structure Stop (n : Nat) (S : Nat → Prop) (a k : Nat) : Prop where
  fromStart : a ≤ k
  untilEnd : k ≤ n
  endOrMem : k=n ∨ S k
  none : ∀ i, a ≤ i → i < k → ¬ S i

theorem stop_exists (S : Nat → Prop) (le : a ≤ n) : ∃ k, Stop n S a k := by
  suffices h : ∀ d, n-a ≤ d → ∃ k, Stop n S a k from h _ (Nat.le_refl _)
  intro d
  induction d generalizing a with
  | zero =>
    intro e
    exact ⟨n,le,Nat.le_refl _,.inl rfl,fun i hi p => by omega⟩
  | succ d ih =>
    intro e
    by_cases q : a=n ∨ S a
    · exact ⟨a,Nat.le_refl _,le,q,fun i hi p => by omega⟩
    · obtain ⟨k,h⟩ := ih (a:=a+1) (by omega) (by omega)
      refine ⟨k,Nat.le_trans (Nat.le_succ _) h.fromStart,h.untilEnd,h.endOrMem,?_⟩
      intro i hi p u
      by_cases y : i=a
      · exact q (.inr (y ▸ u))
      · exact h.none i (by omega) p u

theorem Stop.mono {S : Nat → Prop} (h : Stop n S a k) (lo : a ≤ j) (hi : j ≤ k) :
    Stop n S j k :=
  ⟨hi,h.untilEnd,h.endOrMem,fun i e => h.none i (Nat.le_trans lo e)⟩

theorem Stop.unique {S : Nat → Prop} {l : Nat} (h : Stop n S a k) (e : Stop n S a l) :
    k=l := by
  rcases Nat.lt_trichotomy k l with d|d|d
  · exact (e.none k h.fromStart d (h.endOrMem.resolve_left
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le d e.untilEnd)))).elim
  · exact d
  · exact (h.none l e.fromStart d (e.endOrMem.resolve_left
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le d h.untilEnd)))).elim

theorem Requests.Covers.select {R : Requests Z I D} {x : I → C}
    (h : R.Covers n b M w x) (size : n = totalSize b M w)
    (z : Z) (c : C) (S : Nat → Prop) (f : List Nat) (few : f.length ≤ b) :
    ∃ j k, j+4 < n ∧ j ∉ f ∧ Stop n S j k ∧ R.good z c j k x := by
  obtain ⟨u,hu,clear⟩ := free_band M w few
  have p : ∃ i ∈ List.range (blocks M w),
      R.success z c n M w (beginAt M w u i) x := by
    apply Classical.byContradiction
    intro e
    exact h z c u hu (fun i hi q => e ⟨_,hi,q⟩)
  obtain ⟨i,hi,g⟩ := p
  let a := beginAt M w u i
  have hb : a+span M w+4 ≤ n := size.symm ▸ pos_end (List.mem_range.mp hi) hu
  obtain ⟨k,t⟩ := stop_exists S (show a ≤ n by omega)
  obtain ⟨r,hr,e,m⟩ := g k t.fromStart t.untilEnd
  have p : a+2*r < a+span M w := by unfold span; omega
  have q := pos_lt (List.mem_range.mp hi) u
  exact ⟨a+2*r,k,by omega,clear _ (Nat.le_trans (pos_le M w u i) (Nat.le_add_right _ _))
    (Nat.lt_of_lt_of_le p q),t.mono (Nat.le_add_right _ _) e,m⟩

/-- All allowed changes at the chosen index have color c. The old
vector itself never enters this requirement. -/
def Universal (b : Nat) (table : Tape A n → C) : Prop :=
  ∀ (v : Tape A n) (c : C) (S : Nat → Prop) (f : List Nat), f.length ≤ b →
    ∃ j k, j+4 < n ∧ j ∉ f ∧ Stop n S j k ∧
      ∀ v', Changed v v' j k → table v' = c

theorem universal (ha : Listed A) (hc : Listed C) (d : C) (b : Nat) :
    ∃ n, 4 ≤ n ∧ ∃ table : Tape A n → C, Universal b table := by
  classical
  obtain ⟨as,ea⟩ := ha
  obtain ⟨cs,ec⟩ := hc
  by_cases e : Nonempty A
  · obtain ⟨a⟩ := e
    let D := (as.length+1)^8
    let M := cs.length^D
    obtain ⟨w,ht,hs,few⟩ := parameters as.length cs.length b M
    let n := totalSize b M w
    let H := weightRange (n*as.length)
    let kl := pairs (List.finRange n) as
    have full (i : Key A n) : i ∈ kl := pairs_mem.mpr ⟨fin_mem _,ea _⟩
    have eq : weightRange kl.length = H := by simp [kl,pairs_len,H]
    obtain ⟨W⟩ : Nonempty (Wt A n H) := eq ▸ weights full
    let R := requests W as a
    let zl := List.finRange (n*H+1)
    have lt : zl.length*cs.length*(b+1) < 2^w := by
      rw [List.length_finRange]
      exact few
    obtain ⟨x,cov⟩ := covering (R:=R) zl fin_mem cs ec d (M:=M) (w:=w) (b:=b) rfl ht hs rfl lt
    refine ⟨n,by unfold n totalSize; omega,fun v => x (total W v),?_⟩
    intro v c S f size
    let z : Fin (n*H+1) := ⟨total W v,Nat.lt_succ_of_le (total_le W v)⟩
    obtain ⟨j,k,bnd,ok,s,g⟩ := cov.select rfl z c S f size
    exact ⟨j,k,bnd,ok,s,fun v' diff => g _ (cells_cover W as a ea diff)⟩
  · exact ⟨5,by decide,fun _ => d,fun v => (e ⟨v 0⟩).elim⟩

end GSH.Trial

namespace GSH
open Trial
variable {A C V B : Type}

/-- Lemma 4.1. 'apply' encodes y minus the image of x by the
product of v followed by t. No algebraic law is needed at this stage. -/
theorem trial_table (ha : Listed A) (hc : Listed C) (hv : Listed V)
    (init : C) (v0 : V) (b : Nat)
    (apply : ∀ n, V → V → Tape A n → B → V) :
    ∃ n, 4 ≤ n ∧ ∃ label : Tape A n → C, ∃ correction : Tape A n → B → V,
      ∀ (v : Tape A n) (S : Nat → Prop) (x y : V) (c : C) (f : List Nat),
        f.length ≤ b → ∃ j k, j+4 < n ∧ j ∉ f ∧ Stop n S j k ∧
          ∀ v', Changed v v' j k → label v' = c ∧
            ∀ t, correction v' t = apply n x y v' t := by
  obtain ⟨n,le,table,h⟩ := universal ha (hc.prod (hv.prod hv)) (init,v0,v0) b
  refine ⟨n,le,fun v => (table v).1,fun v => apply n (table v).2.1 (table v).2.2 v,?_⟩
  intro v S x y c f size
  obtain ⟨j,k,bnd,ok,s,g⟩ := h v (c,x,y) S f size
  refine ⟨j,k,bnd,ok,s,?_⟩
  intro u e
  simp [g u e]

end GSH
