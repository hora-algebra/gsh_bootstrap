module

public import GSH.Counter.Geometry

@[expose] public section

/-! Instantiating Geom.Control, including exact top reduction. -/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mixed Mixed.Geom
variable {g : RawScale}

structure Setup (s : Scale) (g : RawScale) extends Fits s g where
  pre : Nat
  Q₀ : Nat
  τ₀ : Nat
  wide : 100*g.d ≤ pre
  early : 2*Q₀+2 ≤ τ₀
  small : 0<Q₀ ∧ Q₀≤g.d
  first : pre+τ₀+g.d ≤ s.C.toNat
  late : 100*s.C.toNat*g.d ≤ g.base

namespace Setup
variable (w : Setup s g)

theorem active (w : Setup s g) (b : Table s D E) (n : Nat)
    (e : b.kind n≠.passive) : 90*g.base≤n%g.period := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_emod,w.base,w.toFits.period]
  exact b.onset _ (Int.natCast_nonneg _) e

theorem small_stage (w : Setup s g) (n : Nat) (e : n<1505*g.base) :
    (s.stage n).toNat≤2000 ∨ (s.stage n).toNat+1=g.turns := by
  have b : (n:Int)<1505*s.base := by
    have y := Int.ofNat_lt.mpr e
    rw [Int.natCast_mul,w.base] at y
    exact y
  have := w.turns
  have := (s.cyclic n).1
  have := s.softRange n (Int.natCast_nonneg _) b
  omega

def control (a : A) (phase : Nat → High.Line A → Nat) (b : Table s D E) :
    Mixed.Geom.Control (w.toFits.raw a phase b) where
  pre := w.pre
  C := s.C.toNat
  Q₀ := w.Q₀
  τ₀ := w.τ₀
  wide := w.wide
  early := w.early
  small := w.small
  setup := w.first
  late := w.late
  many := w.toFits.many
  kind := fun n => b.kind n
  trim := fun n => b.trim n
  stage := fun n => (s.stage n).toNat
  onset := w.active b
  hards := fun n h => by
    have := b.hard n (Int.natCast_nonneg _) h
    change 200≤(s.theta n).toNat
    omega
  low := w.small_stage
  stage_mod := fun n => by
    rw [Int.natCast_emod,w.toFits.period,←s.stage_mod]
  kind_mod := fun n => by
    rw [Int.natCast_emod,w.toFits.period,←b.kind_mod]
  trim_mod := fun n => by
    rw [Int.natCast_emod,w.toFits.period,←b.trim_mod]
  agrees := fun support large => w.toFits.hard support large

end Setup
end GSH.Counter
