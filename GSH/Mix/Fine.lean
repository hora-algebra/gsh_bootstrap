module

public import GSH.Mix.Angular

@[expose] public section

/-!
Arithmetic used for the fine labels (§§7.4–7.7). The ordinary product
bound is independent of its first radix, as required for the fine order.
-/

set_option autoImplicit false
namespace GSH.Mix.Fine
open GSH.Mix.Carry

variable {c : Clock} {m i : Nat} {x y z : Nat → Int} {C e k : Int}

/-- Ordinary, nontruncated weights do not amplify an error of size ≥ 7,
even with six signed summands. -/
theorem plain_bound (source : Bounded c x m) (target : Canonical c y m)
    (plain : c.lost m = 0) (atLeast : 7 ≤ C)
    (lo : -C ≤ e) (hi : e ≤ C)
    (eq : val c x m + e = val c y m + k*c.w m) :
    -C ≤ k ∧ k ≤ C := by
  obtain ⟨lb,ub⟩ := source.prefix
  obtain ⟨ly,uy⟩ := target.range m (Nat.le_refl _)
  have p := c.pos m
  have bound := Int.mul_le_mul_of_nonneg_right atLeast (show 0 ≤ c.w m - 1 by omega)
  rw [Int.mul_sub,Int.mul_one,Int.mul_sub,Int.mul_one] at bound
  apply GSH.Mix.Angular.scale_bound p
  · rw [Int.neg_mul]
    omega
  · omega

/-- Carrying down through an arbitrary ordinary block. -/
theorem plain_down (source : Bounded c x m) (target : Canonical c y m)
    (plain : c.lost m = 0) (atLeast : 7 ≤ C)
    (lo : -C ≤ e) (hi : e ≤ C)
    (eq : val c x m + e = val c y m + k*c.w m) :
    ∀ i, i < m → Close (c.b i) (y i) (x i) C := by
  induction m generalizing k with
  | zero => intro i h; omega
  | succ j ih =>
    have lost := c.lostNonneg j
    have bit := c.bit j
    have add := c.add j
    have p : c.lost j = 0 := by omega
    have q : c.skip j = 0 := by omega
    let w := y j - x j + k*c.b j
    have small : val c x j + e = val c y j + w*c.w j := by
      rw [val,val,c.step,q,Int.sub_zero,←Int.mul_assoc] at eq
      dsimp [w]
      rw [Int.add_mul,Int.sub_mul]
      omega
    have src := source.lower (Nat.le_succ _)
    have tgt := target.down (Nat.le_succ _)
    intro i hi'
    by_cases equal : i=j
    · subst i
      exact ⟨k,plain_bound src tgt p atLeast lo hi small⟩
    · exact ih src tgt p small _ (by omega)

/-- Compare a canonical output against the raw digit sums of even
negative digit expansions. -/
theorem plain_six (p : List (Nat → Int)) (lim : p.length ≤ 6)
    (ok : ∀ f, f ∈ p → Signed c f m)
    (target : Canonical c y m) (plain : c.lost m = 0) (atLeast : 7 ≤ C)
    (cl : Close (c.w m) (val c y m) ((p.map fun f => val c f m).sum) C)
    (im : i < m) : Close (c.b i) (y i) (merge p i) C := by
  obtain ⟨k,lo,hi⟩ := cl
  have start : val c (merge p) m +
       (val c y m - (p.map fun f => val c f m).sum + k*c.w m)
       = val c y m + k*c.w m := by
    rw [value_merge]
    omega
  exact plain_down (merged_bound ok lim) target plain atLeast lo hi start _ im

theorem raw_sum (left : Signed c x m) (right : Signed c y m)
    (target : Canonical c z m) (plain : c.lost m = 0) (atLeast : 7 ≤ C)
    (cl : Close (c.w m) (val c z m) (val c x m + val c y m) C)
    (im : i < m) : Close (c.b i) (z i) (x i+y i) C := by
  have ok : ∀ f, f ∈ [x,y] → Signed c f m := by
    intro f h
    simp at h
    rcases h with h | h
    · exact h.symm ▸ left
    · exact h.symm ▸ right
  have h := plain_six [x,y] (by simp) ok target plain atLeast (by simpa using cl) im
  simpa [merge] using h

theorem canonical_signed (a : Canonical c x m) : Signed c x m := by
  intro i hi
  obtain ⟨lo,up⟩ := a.digits i hi
  have := c.bnd i
  omega

theorem plain_digit (left : Canonical c x m) (target : Canonical c z m)
    (plain : c.lost m = 0) (atLeast : 7 ≤ C)
    (cl : Close (c.w m) (val c z m) (val c x m) C) (im : i < m) :
    Close (c.b i) (z i) (x i) C := by
  have ok : ∀ f, f ∈ [x] → Signed c f m := by
    intro f h
    simp at h
    exact h.symm ▸ canonical_signed left
  have h := plain_six [x] (by simp) ok target plain atLeast (by simpa using cl) im
  simpa [merge] using h


/-- Coarse variant with omissions. It is stated for a cyclic comparison,
which is the form needed for both short lists. -/
theorem coarse_six (p : List (Nat → Int)) (lim : p.length ≤ 6)
    (ok : ∀ f, f ∈ p → Signed c f m)
    (target : Canonical c y m)
    (cl : Close (c.w m) (val c y m) ((p.map fun f => val c f m).sum) C)
    (room : C + 7*c.lost m < c.b 0)
    (im : i < m) : Close (c.b i) (y i) (merge p i) (C+7*c.lost m+7) := by
  have err := cl.radius
  obtain ⟨k,lo,hi⟩ := cl
  let e := val c y m - (p.map fun f => val c f m).sum + k*c.w m
  have start : Cut c (merge p) y m C m e k := by
    dsimp [e]
    refine ⟨Nat.le_refl _,by omega,by omega,?_⟩
    rw [value_merge]
    omega
  exact start.all_digits ⟨merged_bound ok lim,target,err,room⟩ im

theorem coarse_digit (left : Canonical c x m) (target : Canonical c y m)
    (cl : Close (c.w m) (val c y m) (val c x m) C)
    (room : C + 7*c.lost m < c.b 0) (im : i < m) :
    Close (c.b i) (y i) (x i) (C+7*c.lost m+7) := by
  have ok : ∀ f, f ∈ [x] → Signed c f m := by
    intro f h
    simp at h
    exact h.symm ▸ canonical_signed left
  have h := coarse_six [x] (by simp) ok target (by simpa using cl) room im
  simpa [merge] using h

theorem coarse_pair (left : Signed c x m) (right : Signed c y m)
    (target : Canonical c z m)
    (cl : Close (c.w m) (val c z m) (val c x m + val c y m) C)
    (room : C + 7*c.lost m < c.b 0) (im : i < m) :
    Close (c.b i) (z i) (x i+y i) (C+7*c.lost m+7) := by
  have ok : ∀ f, f ∈ [x,y] → Signed c f m := by
    intro f h
    simp at h
    rcases h with h | h
    · exact h.symm ▸ left
    · exact h.symm ▸ right
  have h := coarse_six [x,y] (by simp) ok target (by simpa using cl) room im
  simpa [merge] using h


end GSH.Mix.Fine

