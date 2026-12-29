module

public import GSH.Ordinary.Mechanism
public import GSH.Physical.Frame

@[expose] public section

/-!
Use the physical unit for every marker scale and every bound in
the trial recursion. Insert a guard block of physical width DQ
under the first reporting block. The first width may be padded
by any positive factor fixed before choosing the first marker.
-/
set_option autoImplicit false
namespace GSH.Scaled
open Ordinary

structure Root (τ : Int) (k : Nat) where
  a : Ordinary.Scale τ k
  D : Int
  Q : Int
  first : Int
  dp : 0<D
  qp : 0<Q
  fp : 0<first
  filled : D*Q*first∣a.w 0

namespace Root
variable {τ : Int} {k i j : Nat} (R : Root τ k)

def width : Nat → Int
| 0 => R.first
| h+1 => R.a.w (h+1)

noncomputable def unit : Nat → Int
| 0 => R.Q
| h+1 => R.a.unit (h+1)/R.D

noncomputable def top (i : Nat) := R.unit i * R.width i
noncomputable def base (i : Nat) := R.D*R.unit i
noncomputable def edge (i : Nat) := R.D*R.top i

theorem wp (i : Nat) : 0<R.width i := by
  cases i
  · exact R.fp
  · exact R.a.pos _

theorem ep : 0<R.D*R.Q := Int.mul_pos R.dp R.qp
theorem lead : R.D*R.Q∣R.a.w 0 := Int.dvd_trans (Int.dvd_mul_right ..) R.filled
theorem scale : R.D*R.Q≤R.a.w 0 := Int.le_of_dvd (R.a.pos 0) R.lead

theorem front (j : Nat) : R.a.w 0 ∣ (R.a.lev j).L := by
  have := R.a.onward (Nat.zero_le j)
  rwa [Ordinary.Scale.unit,Int.one_mul] at this

theorem delay (j : Nat) : R.a.w 0 ∣ (R.a.lev (j+1)).T :=
  Int.dvd_trans (R.front j) (R.a.before (Nat.le_refl j))

theorem base_first : R.base 0=R.D*R.Q := rfl

theorem base_step (j : Nat) : R.base (j+1)=R.a.unit (j+1) := by
  have u : R.D∣R.a.unit (j+1) :=
    Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_trans R.lead
      (Int.dvd_trans (R.delay j) (Int.dvd_mul_left ..)))
  exact Int.mul_ediv_cancel' u

theorem bp (i : Nat) : 0<R.base i := by
  cases i with
  | zero => exact R.ep
  | succ j => rw [R.base_step];exact R.a.unit_pos _

theorem up (i : Nat) : 0<R.unit i := by
  by_cases h : R.unit i≤0
  · have z : R.base i≤0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt R.dp) h
    have := R.bp i
    omega
  omega

theorem tp (i : Nat) : 0<R.top i := Int.mul_pos (R.up _) (R.wp _)

theorem side (i : Nat) : R.D*R.Q∣R.base i := by
  cases i with
  | zero => exact Int.dvd_refl _
  | succ j =>
    rw [R.base_step]
    exact Int.dvd_trans R.lead (Int.dvd_trans (R.delay j) (Int.dvd_mul_left ..))

theorem edge_eq (i : Nat) : R.edge i=R.base i*R.width i := (Int.mul_assoc ..).symm

theorem within (i : Nat) : R.edge i∣R.a.unit i*R.a.w i := by
  rw [R.edge_eq]
  cases i with
  | zero =>
    rw [Ordinary.Scale.unit,Int.one_mul]
    exact R.filled
  | succ j => rw [R.base_step,width]; exact Int.dvd_refl _

theorem onward (h : i≤j) : R.edge i∣(R.a.lev j).L :=
  Int.dvd_trans (R.within i) (R.a.onward h)

theorem total (i : Nat) : R.D∣R.a.total i :=
  Int.dvd_trans (Int.dvd_mul_right R.D R.Q) (Int.dvd_trans R.lead
    (Int.dvd_trans (R.front _) (R.a.total_div i)))

theorem prior (h : i<j) : R.edge i∣R.base j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [R.base_step]
    exact Int.dvd_trans (R.within _) (R.a.prior h)

end Root
end GSH.Scaled
