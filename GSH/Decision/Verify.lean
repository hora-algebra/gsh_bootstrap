module

public import GSH.Decision.Test
public import GSH.Aperiodic.Necessity

@[expose] public section

set_option autoImplicit false
namespace GSH.Decision
variable {A Q : Type} {states : List Q} {alphabet : List A}
  {C : Machine A Q} {f g : Q → Q} {m n i j : Nat}

open Aperiodic

/-- Once all contexts stabilize at some exponent, they stabilize at
the length of any complete state list. This argument also works when
some distinct states recognize the same right language. -/
theorem threshold (hq : ∀ q, q ∈ states) (a : Aperiodic C.lang)
    (x y z : Word A) :
    agrees C states.length (move C x) (move C y) (move C z) := by
  obtain ⟨n,e⟩ : ∃ n, StableAt C.lang n := a
  obtain ⟨d,pos,back⟩ := ends_periodic hq (move C y) (move C x C.start)
  have large : n≤states.length+n*d :=
    Nat.le_trans (Nat.le_mul_of_pos_right n pos) (Nat.le_add_left ..)
  have u := (agrees_iff C x y z (states.length+n*d)).mpr (e.up large x y z)
  unfold agrees at u
  rw [show states.length+n*d+1=states.length+1+n*d by omega,
      back _ (Nat.le_refl _) n,back _ (by omega) n] at u
  exact u

variable (C : Machine A Q) [DecidablePred C.accepts] [DecidableEq Q]

theorem test_correct (ha : ∀ a, a ∈ alphabet) (hq : ∀ q, q ∈ states) :
    test C alphabet states=true ↔ Aperiodic C.lang := by
  rw [test_iff C ha hq]
  constructor
  · exact fun k => ⟨states.length, fun x y z =>
      (agrees_iff C x y z _).mp (k x y z)⟩
  · exact threshold hq

theorem exceeds_zero (ha : ∀ a, a ∈ alphabet) (hq : ∀ q, q ∈ states)
    (no : test C alphabet states=false) : ¬AtMost 0 C.lang := by
  intro starfree
  have h := (test_correct C ha hq).mpr (starFree_aperiodic starfree)
  simp [no] at h

end GSH.Decision
