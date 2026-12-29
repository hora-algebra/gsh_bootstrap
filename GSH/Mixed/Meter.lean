import GSH.Mixed.Walk
import GSH.Mixed.Geom.Relabel
/-!
Which questions about a real frame suffice to execute the
entire certified port transition? The only low count readings
are its residue modulo m, its exact tiny residual when present,
and the projected status and right offset. All preview
quantities are offsets in copies, measured from the same end.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M V : Type} {g : RawScale} {R : Raw α g} {K : Geom.Control R}

structure Meter (K : Geom.Control R) where
  m : Nat
  cut : Nat
  room : 30*g.d + K.τ₀ ≤ cut
  short : cut < m
  early : m ≤ g.base
  dividing : m ∣ g.period

namespace Meter

variable (Y : Meter K)

def tiny (n : Nat) : Option Nat :=
  if n%g.period ≤ Y.cut then some (n%g.period) else none

structure Reports (p r : Plan) : Prop where
  qty : p.q=r.q
  start : p.i=r.i
  near : p.near=r.near
  preview : p.n-p.w=r.n-r.w
  anchor : p.n-p.b=r.n-r.b
  offset : (K.kind p.n).right → min (3*g.d+1) (K.trim p.n)=min (3*g.d+1) (K.trim r.n)
  status : K.kind p.n=K.kind r.n
  residue : p.n%Y.m=r.n%Y.m
  small : Y.tiny p.n=Y.tiny r.n

structure Pair (p r : Plan)  : Prop extends Reports Y p r where
  left : p.Good K
  right : r.Good K
  first : 200≤R.top p.n
  second : 200≤R.top r.n

theorem large (p : Plan) (ready : p.Good K) (ok : Y.cut < p.n%g.period) :
    Y.cut-6*g.d ≤ p.copies K ∧ p.stamp K=false ∧ p.extra K=false ∧ p.chosen K=p.w := by
  have := Y.room
  have := ready.trim
  have := ready.del_ends
  have := ready.v_bounds
  have := Nat.mod_le p.n g.period
  have := Nat.le_mul_of_pos_right (p.n%g.period) ready.positive
  have h : p.e K + (p.n%g.period-6*g.d) ≤ p.w := by
    unfold Plan.e
    rcases p.del_cases K with a|⟨_,_,a⟩ <;> omega
  simp only [Plan.copies,Plan.stamp,Plan.extra,Plan.m,decide_eq_false_iff_not]
  refine ⟨by omega,by omega,by omega,?_⟩
  unfold Plan.chosen Plan.m
  split
  · rfl
  split <;> omega

theorem unshortened (p : Plan) (ready : p.Good K) (ok : 200≤R.top p.n)
    (fixed : p.del K=0) :
    Y.cut-6*g.d ≤ p.copies K ∧ p.stamp K=false ∧ p.extra K=false ∧ p.chosen K=p.w := by
  have := Y.early
  have := Y.short
  have := Nat.mul_le_mul_right g.base ok
  have := R.lower p.n
  have := ready.trim
  have := ready.v_bounds
  simp [Plan.copies,Plan.stamp,Plan.extra,Plan.chosen,Plan.e,fixed]
  omega

theorem full (p : Plan) (ok : 200≤R.top p.n) (t : p.n%g.period ≤ Y.cut) :
    g.period ≤ p.n := by
  have := Y.early
  have := Y.short
  have := Nat.mul_le_mul_right g.base ok
  have := R.lower p.n
  have := g.positive
  by_cases lt : p.n<g.period
  · rw [Nat.mod_eq_of_lt lt] at t
    omega
  omega

theorem cuts (p : Plan) (ok : g.period ≤ p.n) :
    0<p.del K ↔
      (K.stage (p.n%g.period) ≤ 2000 ∨ K.stage (p.n%g.period)+1=g.turns) ∧
      p.i ≤ p.n%g.period := by
  have pos := K.scales.1
  have div := Nat.div_pos ok pos
  have mul := Nat.mul_pos div pos
  have et := Nat.mod_add_div p.n g.period
  rw [Nat.mul_comm g.period] at et
  unfold Plan.del Geom.Control.attempt
  rw [K.stage_mod p.n]
  split <;> omega

end Meter
end
end GSH.Mixed.Cold
