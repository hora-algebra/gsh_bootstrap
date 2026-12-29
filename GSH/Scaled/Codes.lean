module

public import GSH.Scaled.Root

@[expose] public section

/-!
A late block uses exactly the same physical weight as in the unit
construction. The early block has a new physical weight DQ. Compare
against the unguarded layout before dividing all lengths by D.
-/
set_option autoImplicit false

namespace GSH.Scaled.Root
open Ordinary
variable {τ : Int} {k i j : Nat} {x : Int} (R : Root τ k)

noncomputable def bias (i h : Nat) := R.a.bias i h / R.D

noncomputable def move (i h : Nat) (x : Int) := R.bias i h + R.unit i*x

noncomputable def virtual : Nat → Int → Int
| 0,x => R.D*R.Q*x
| _+1,x => x

theorem skip (i h : Nat) : R.a.w 0∣R.a.bias i h := by
  cases i with
  | zero => exact Int.dvd_add (R.delay _) (Int.dvd_refl _)
  | succ j =>
    have d : R.a.w 0 ∣ R.a.unit (j+1) :=
      Int.dvd_trans (R.delay _) (Int.dvd_mul_left ..)
    exact Int.dvd_trans d (Int.dvd_trans (Int.dvd_mul_right ..) (R.a.aligned _))

theorem scaled (i h : Nat) : R.D*R.bias i h=R.a.bias i h :=
  Int.mul_ediv_cancel' (Int.dvd_trans (Int.dvd_mul_right ..)
    (Int.dvd_trans R.lead (R.skip i h)))

theorem aligned (i h : Nat) : R.Q∣R.bias i h := by
  apply Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt R.dp)
  rw [R.scaled]
  exact Int.dvd_trans R.lead (R.skip i h)

theorem multiples (i : Nat) : R.Q∣R.unit i :=
  Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt R.dp) (R.side i)

theorem scaled_move (i h : Nat) (x : Int) :
    R.D*R.move i h x=R.a.bias i h+R.a.unit i*R.virtual i x := by
  rw [move,Int.mul_add,R.scaled,←Int.mul_assoc]
  cases i with
  | zero => rw [Ordinary.Scale.unit,Int.one_mul];rfl
  | succ j => rw [←base,R.base_step];rfl

theorem filled_le : R.D*R.Q*R.first≤R.a.w 0 :=
  Int.le_of_dvd (R.a.pos 0) R.filled

theorem virtual_signed (d : Signed (R.width i) x) : Signed (R.a.w i) (R.virtual i x) := by
  cases i with
  | succ j => exact d
  | zero =>
    have a := Int.mul_lt_mul_of_pos_left d.1 R.ep
    have b := Int.mul_lt_mul_of_pos_left d.2 R.ep
    rw [Int.mul_neg,width] at a
    rw [width] at b
    have := R.filled_le
    unfold Signed
    rw [virtual]
    omega

theorem codes (i j h : Nat) {x : Int} (d : Signed (R.width i) x) :
    Enc (R.unit j) (R.width j) (R.move i h x) (if j=i then x else 0) := by
  cases j with
  | zero =>
    have b : R.unit 0*R.width 0∣R.bias i h := by
      apply Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt R.dp)
      rw [R.scaled,←Int.mul_assoc]
      exact Int.dvd_trans R.filled (R.skip _ _)
    cases i with
    | zero => exact at_block (R.up _) _ b
    | succ j =>
      have p : R.unit 0*R.width 0∣R.unit (j+1) :=
        Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt R.dp) (R.prior (Nat.succ_pos j))
      exact padding (R.up _) (Int.dvd_add b (Int.dvd_trans p (Int.dvd_mul_right ..)))
  | succ j =>
    have e := R.a.codes i (j+1) h (R.virtual_signed d)
    rw [←R.scaled_move,←R.base_step j] at e
    unfold Enc base at e
    rw [Int.mul_ediv_mul_of_pos _ _ R.dp] at e
    by_cases eq : j+1=i
    · subst i
      exact e
    rw [ite_eq_right eq] at e ⊢
    exact e

end GSH.Scaled.Root

