module

public import GSH.Scaled.Stages
public import GSH.Coarse.Unique

@[expose] public section

/-!
The order is unconstrained by the code hierarchy. In particular
we can place the inner certificate after all ordinary levels
and still choose all guard digits after the inner request.
-/
set_option autoImplicit false
namespace GSH.Scaled
open Coarse Ordinary Stages Multiple
variable {σ δ : Int} {k n f c : Nat} {p : Parts (n+4)}

structure Transfer (σ : Int) (k : Nat) (p : Parts (n+4)) where
  R : Root σ k
  matchW : ∀ i, R.width (index i)=(p i).width

namespace Transfer
variable (C : Transfer σ k p)

noncomputable def high := C.R.a.total (n+3)/C.R.D

theorem high_eq : C.R.D*C.high=C.R.a.total (n+3) :=
  Int.mul_ediv_cancel' (C.R.total (n+3))

theorem high_pos : 0<C.high := by
  by_cases e : C.high≤0
  · have h := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt C.R.dp) e
    rw [C.high_eq] at h
    exact False.elim (Int.not_le_of_gt (C.R.a.total_pos _) h)
  omega

theorem through (i : Index n) :
    C.R.unit (index i)*(p i).width ∣ C.high := by
  apply Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt C.R.dp)
  rw [C.high_eq,←C.matchW]
  exact Int.dvd_trans (C.R.onward (last i)) (C.R.a.total_div _)

theorem prior {i j : Index n} (less : index i<index j) :
    C.R.unit (index i)*(p i).width ∣ C.R.unit (index j) := by
  rw [←C.matchW]
  exact Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt C.R.dp) (C.R.prior less)

noncomputable def W : Weights p where
  N := C.high
  q := fun i => C.R.unit (index i)
  positive := C.high_pos
  pos := fun _ => C.R.up _
  divides := C.through
  prior := by
    intro i j ne
    have q : index i≠index j := fun h => ne (injective h)
    by_cases h : index i<index j
    · exact .inl (C.prior h)
    · exact .inr (C.prior (by omega))

theorem cap_div (i : Index n) {j : Nat} (le : index i≤j) :
    C.R.D*C.W.top i∣(C.R.a.lev j).L := by
  change C.R.D*(C.R.unit (index i)*(p i).width)∣_
  rw [←C.matchW]
  exact C.R.onward le

theorem link (i : Index n) {j : Nat} (le : index i≤j) :
    C.W.top i∣(C.R.a.lev j).L/C.R.D := by
  apply Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt C.R.dp)
  have e := C.cap_div i le
  rwa [Int.mul_ediv_cancel' (Int.dvd_trans (Int.dvd_mul_right ..) e)]

theorem gap (i : Index n) {j : Nat} (lo : j<index i) :
    (C.R.a.lev j).L∣C.R.D*C.W.q i := by
  change _∣C.R.base (index i)
  cases eq : index i with
  | zero => omega
  | succ v =>
    rw [C.R.base_step]
    exact Int.dvd_trans (C.R.a.before (show j≤v by omega)) (Int.dvd_mul_left ..)

variable {E : Index n → Type} {U : Demand (n+4)}
    {G : Dispatch E U δ f c} (B : Transfer σ k G.part)

theorem signed {t : Tag G.part} {x : Words G.part} (h : G.L t x) :
    Signed (B.R.width (index t.1)) (val x t.1) := by
  rw [B.matchW]
  exact val_signed (G.lb h) _

noncomputable def place (hint : Tag G.part → Fin n)
    (guard : Tag G.part → Guard B.R.Q) : Place G where
  W := B.W
  Q := B.R.Q
  pos := B.R.qp
  div := fun i => B.R.multiples (index i)
  bias := fun t => B.R.bias (index t.1) (hint t).val
  aligned := fun _ => B.R.aligned _ _
  valid := by
    intro t x left j
    rw [←B.matchW]
    have e := B.R.codes (index t.1) (index j) (hint t).val (B.signed left)
    by_cases same : j=t.1
    · subst j
      rw [ite_eq_left rfl] at e
      exact e
    · rw [ite_eq_right (fun h => same (injective h))] at e
      rw [val_zero (G.foreign left) same]
      exact e
  guard := guard

end Transfer
end GSH.Scaled

