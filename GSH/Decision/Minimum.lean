module

public import GSH.Decision.Verify
public import GSH.Aperiodic.SFStarFree

@[expose] public section

set_option autoImplicit false
namespace GSH.Decision
variable {A Q : Type} {states : List Q} {alphabet : List A}
  {C : Machine A Q} {f g : Q → Q} {m n i j : Nat}

variable (C : Machine A Q) [DecidablePred C.accepts] [DecidableEq Q]

theorem exactly_zero (ha : ∀ a, a ∈ alphabet) (hq : ∀ q, q ∈ states) :
    height C alphabet states=0 ↔ AtMost 0 C.lang := by
  have regular : Regular C.lang := ⟨Q,C,⟨_,hq⟩,rfl⟩
  rw [starFree_iff_aperiodic ⟨_,ha⟩ regular,←test_correct C ha hq]
  unfold height
  cases test C alphabet states <;> simp

/-- The computation is independent of any of the witnesses for the upper
bound. Both lists can be supplied directly by the caller. -/
theorem minimum_of_bound (upper : AtMost 1 C.lang)
    (ha : ∀ a, a ∈ alphabet) (hq : ∀ q, q ∈ states) (n : Nat) :
    AtMost n C.lang ↔ height C alphabet states≤n := by
  cases n with
  | zero => exact (exactly_zero C ha hq).symm.trans (by omega)
  | succ k =>
    have small : height C alphabet states ≤ 1 := by
      unfold height
      split <;> omega
    exact ⟨fun _ => Nat.le_trans small (by omega), fun _ => upper.up (by omega)⟩

theorem realizes_of_bound (upper : AtMost 1 C.lang)
    (ha : ∀ a, a ∈ alphabet) (hq : ∀ q, q ∈ states) :
    (∃ e : Expr A, e.eval=C.lang ∧ e.height=height C alphabet states) ∧
    (∀ e : Expr A, e.eval=C.lang → height C alphabet states≤e.height) := by
  have best (e : Expr A) (he : e.eval=C.lang) :=
    (minimum_of_bound C upper ha hq e.height).mp ⟨e,Nat.le_refl _,he⟩
  obtain ⟨e,h,he⟩ := (minimum_of_bound C upper ha hq _).mpr (Nat.le_refl _)
  exact ⟨⟨e,he,Nat.le_antisymm h (best e he)⟩,best⟩

end GSH.Decision
