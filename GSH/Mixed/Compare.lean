module

public import GSH.Mixed.Meter

@[expose] public section

/-!
On a long frame a hidden deletion count can affect only the
number of plain blocks past the common transient. When a short
residual survives, every exceptional stamp bit and the new
retained length are forced by the offset readings.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Meter
open Geom Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {g : RawScale} {R : Raw α g} {K : Geom.Control R}
variable {Y : Meter K} {p r : Plan}

def Broad (Y : Meter K) (p : Plan) :=
  Y.cut-6*g.d ≤ p.copies K ∧ p.stamp K=false ∧ p.extra K=false ∧ p.chosen K=p.w

structure Short (K : Geom.Control R) (p r : Plan) : Prop where
  del : 0<p.del K
  other : 0<r.del K
  same : p.n%g.period=r.n%g.period

namespace Pair
variable (h : Y.Pair p r)
include h

theorem dichotomy : Y.Broad p ∧ Y.Broad r ∨ Short K p r := by
  have e := h.small
  unfold tiny at e
  split at e
  next a =>
    split at e
    next b =>
      have c := Option.some.inj e
      have q : 0<p.del K ↔ 0<r.del K := by
        rw [cuts p (Y.full p h.first a),cuts r (Y.full r h.second b),c,h.start]
      by_cases ok : 0<p.del K
      · exact .inr ⟨ok,q.mp ok,c⟩
      exact .inl ⟨Y.unshortened p h.left h.first (by omega),
        Y.unshortened r h.right h.second (by omega)⟩
    next => contradiction
  next a =>
    split at e
    next => contradiction
    next b => exact .inl ⟨Y.large p h.left (by omega),Y.large r h.right (by omega)⟩

theorem end_diff (known : p.n-p.chosen K=r.n-r.chosen K) :
    p.n-p.v K=r.n-r.v K := by
  have z := h.preview
  have e := h.status
  by_cases a : (K.kind p.n).right
  · have b := h.offset a
    have := h.left.trim
    simp only [Plan.v,←e,a,true_and]
    split <;> split <;> omega
  · simp only [Plan.v,←e,a,Bool.false_eq_true,false_and,ite_false,known]

theorem after_short (s : Short K p r) :
    p.n-p.e K=r.n-r.e K ∧ p.n-p.cap K=r.n-r.cap K ∧ p.m K=r.m K := by
  have a := s.del
  have b := s.other
  have er := s.same
  have de := p.del_cases K
  have df := r.del_cases K
  have z := h.start
  have y := h.anchor
  have := h.left.del_ends
  have := h.right.del_ends
  have u : p.n-p.e K=r.n-r.e K := by unfold Plan.e; omega
  have v : p.n-p.cap K=r.n-r.cap K := by
    have := h.left.right
    have := h.right.right
    unfold Plan.cap
    split <;> split <;> omega
  exact ⟨u,v,by unfold Plan.m; omega⟩

theorem chosen (s : Short K p r) : p.n-p.chosen K=r.n-r.chosen K := by
  obtain ⟨u,v,m⟩ := h.after_short s
  have := s.del
  have := s.other
  have := h.preview
  have := h.left.ordered
  have := h.right.ordered
  have := h.left.del_ends
  have := h.right.del_ends
  unfold Plan.chosen
  rw [ite_eq_right (Nat.ne_of_gt s.del), ite_eq_right (Nat.ne_of_gt s.other),m]
  split <;> omega

theorem trim : p.n-p.v K=r.n-r.v K := by
  apply h.end_diff
  rcases h.dichotomy with ⟨a,b⟩|s
  · rw [a.2.2.2,b.2.2.2,h.preview]
  exact h.chosen s

theorem extra : p.extra K=r.extra K := by
  rcases h.dichotomy with ⟨a,b⟩|s
  · rw [a.2.2.1,b.2.2.1]
  simp [Plan.extra,h.qty,s.same,h.near,s.del,s.other]

theorem stamp : p.stamp K=r.stamp K := by
  rcases h.dichotomy with ⟨a,b⟩|s
  · rw [a.2.1,b.2.1]
  simp [Plan.stamp,s.del,s.other,(h.after_short s).2.2]

theorem retained : p.copies K=r.copies K ∨
    Y.cut-6*g.d ≤ p.copies K ∧ Y.cut-6*g.d ≤ r.copies K := by
  rcases h.dichotomy with ⟨a,b⟩|s
  · exact .inr ⟨a.1,b.1⟩
  have := (h.after_short s).1
  have := h.left.v_bounds
  have := h.right.v_bounds
  have := h.trim
  left
  unfold Plan.copies
  omega

end Pair
end
end GSH.Mixed.Cold.Meter
