module

public import GSH.Mixed.Compare

@[expose] public section

/-!
Residue of a long retained power and product of a stamped
deletion. Only true positive multiples of the full period can
provide summands to the exceptional product.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Meter.Pair
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M V : Type} {g : RawScale} {R : Raw α g} {K : Geom.Control R}
variable {Y : Meter K} {p r : Plan}

theorem fullTurn {n m : Nat} (d : g.period ∣ n) (e : g.period ∣ m)
    (a : 0<n) (b : 0<m) {T : Action α M V} (sat : Geom.Stable T K) (u : Word α) :
    T.prod (power u n)=T.prod (power u m) := by
  have k : K.τ₀≤g.period := by
    have := K.scales; have := K.margins
    have := Nat.le_mul_of_pos_right (100*K.τ₀) g.positive
    omega
  rw [←sat u n m (Nat.le_trans k (Nat.le_of_dvd a d)) e,
    ←sat u m n (Nat.le_trans k (Nat.le_of_dvd b e)) d,Nat.add_comm]

variable (h : Y.Pair p r)
include h

theorem stamp_product {T : Action α M V} (sat : Geom.Stable T K) (u : Word α)
    (stamp : p.stamp K) :
    T.prod (power u (p.del K))=T.prod (power u (r.del K)) := by
  have ro := h.stamp.symm.trans stamp
  exact fullTurn (p.del_divides K) (r.del_divides K)
    (of_decide_eq_true stamp).1 (of_decide_eq_true ro).1 sat u

theorem congruent : (p.copies K)%Y.m=(r.copies K)%Y.m := by
  obtain ⟨i,j,eq⟩ := Nat.mod_eq_mod_iff.mp h.residue
  obtain ⟨l,fl⟩ := Nat.dvd_trans Y.dividing (p.del_divides K)
  obtain ⟨k,fk⟩ := Nat.dvd_trans Y.dividing (r.del_divides K)
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨i+l,j+k,?_⟩
  have := h.left.split
  have := h.right.split
  have := h.left.v_bounds
  have := h.right.v_bounds
  have := h.trim
  have := h.start
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm l,Nat.mul_comm k]
  omega

variable {I D P : Type} {q : Inquiry (Symbol α M D g.d) I V}
  {c : q.Reader} (H : Interface c P) (T : Action α M V)

theorem transport {Z : Cycle c.Display} (lead : Z.start+6*g.d≤Y.cut)
    (step : Z.step ∣ Y.m) (z : c.Display) (x v : Wire α M D P g.d) (u : Word α) :
    H.walk T z (x++Tape.plain (power u (p.copies K))++v)=
      H.walk T z (x++Tape.plain (power u (r.copies K))++v) := by
  rcases h.retained with e|⟨a,b⟩
  · rw [e]
  exact H.power T Z z x v u (by omega) (by omega) step h.congruent

end
end GSH.Mixed.Cold.Meter.Pair
