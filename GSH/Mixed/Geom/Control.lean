module

public import GSH.Mixed.Geom.Symbol

@[expose] public section

/-!
The count information used in the definition of the geometric
projection. Only top residues are needed to decide on erasure.
The value judged hard at a pair of natural endpoints is required
to agree with the count code on actual powers large enough for
the service layout. No tile or alignment-side information enters
these fields.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High
variable {α : Type} {g : RawScale}

structure Control (R : Raw α g) where
  pre : Nat
  C : Nat
  Q₀ : Nat
  τ₀ : Nat
  wide : 100*g.d ≤ pre
  early : 2*Q₀+2 ≤ τ₀
  small : 0<Q₀ ∧ Q₀≤g.d
  setup : pre+τ₀+g.d ≤ C
  late : 100*C*g.d ≤ g.base
  many : 10000 ≤ g.turns
  kind : Nat → Kind
  trim : Nat → Nat
  stage : Nat → Nat
  onset : ∀ n, kind n ≠ .passive → 90*g.base ≤ n%g.period
  hards : ∀ n, (kind n).hard → 200 ≤ R.top n
  low : ∀ n, n < 1505*g.base → stage n ≤ 2000 ∨ stage n+1=g.turns
  stage_mod : ∀ n, stage n = stage (n%g.period)
  kind_mod : ∀ n, kind n = kind (n%g.period)
  trim_mod : ∀ n, trim n = trim (n%g.period)
  agrees : ∀ {w l r q f}, R.Support w l r q f →
    200 ≤ R.top (R.count f q l r) →
    (R.hard w l r ↔ (kind (R.count f q l r)).hard)

variable {R : Raw α g}
namespace Control
variable (B : Control R)

def attempt (n : Nat) : Prop :=
  1 ≤ n/g.period ∧ (B.stage n ≤ 2000 ∨ B.stage n+1=g.turns)

theorem margins : 100*g.d ≤ B.pre ∧ B.pre ≤ B.C ∧ B.τ₀ ≤ B.C ∧
    100*B.C ≤ g.base ∧ 100*B.τ₀*g.d ≤ g.base := by
  have := B.wide
  have := B.setup
  have := B.late
  have := Nat.le_mul_of_pos_right (100*B.C) g.positive
  have := Nat.mul_le_mul_right g.d (show 100*B.τ₀ ≤ 100*B.C by omega)
  omega

theorem top_small {n : Nat} (h : n < 1505*g.base) : B.stage n ≤ 2000 ∨
    B.stage n+1=g.turns := B.low n h

end Control
end GSH.Mixed.Geom

