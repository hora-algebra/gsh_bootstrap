module

public import GSH.CountSignal.Receiver

@[expose] public section

/-! Elementary error margins for physical projections. -/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}
variable {g : Pitch p} {δ r g₀ s₀ a₀ p₀ c₀ ℓ χ e₀ : Int} {h' : H}


theorem length (g : Pitch p) : p.Z<g.q*p.W := by
  have h := Int.mul_le_mul_of_nonneg_right (show 1≤g.q from g.pos) (Int.le_of_lt p.wp)
  rw [Int.one_mul] at h
  exact Int.lt_of_lt_of_le p.large.1 h

theorem small_sum (g : Pitch p) (h : Digit p.W v)
    (e : -p.Z≤δ ∧ δ≤p.Z) :
    -(2*(g.q*p.W))≤g.q*v+δ ∧ g.q*v+δ≤2*(g.q*p.W) := by
  have l := Int.mul_nonneg (Int.le_of_lt g.pos) h.1
  have u := Int.mul_lt_mul_of_pos_left h.2 g.pos
  have := length g
  have := p.bottom.xn
  omega

theorem small_pair (g : Pitch p) (l : Digit p.W v)
    (k : Digit p.W n) (h : Digit p.W x) (e : -p.Z≤δ ∧ δ≤p.Z) :
    -(3*(g.q*p.W))≤g.q*(v+(n-x))+δ ∧ g.q*(v+(n-x))+δ≤3*(g.q*p.W) := by
  unfold Digit at *
  have low := Int.mul_lt_mul_of_pos_left (show -p.W<v+(n-x) by omega) g.pos
  rw [Int.mul_neg] at low
  have up := Int.mul_lt_mul_of_pos_left (show v+(n-x)<p.W*2 by omega) g.pos
  rw [←Int.mul_assoc] at up
  have := length g
  have := p.bottom.xn
  omega

theorem nominal (g : Pitch p) (t : Digit p.W v)
    (a : -p.Z≤χ-(s₀-ℓ) ∧ χ-(s₀-ℓ)≤p.Z) :
    -(2*(g.q*p.W))≤g.q*v+χ-(s₀-ℓ) ∧ g.q*v+χ-(s₀-ℓ)≤2*(g.q*p.W) := by
  have := small_sum g t a
  omega

theorem shallow (g : Pitch p) (t : Digit p.W v)
    (a : -p.Z≤χ-(s₀-ℓ) ∧ χ-(s₀-ℓ)≤p.Z)
    (d : -p.Z≤r-c₀ ∧ r-c₀≤p.Z) :
    -(3*(g.q*p.W))≤r-c₀+(g.q*v+χ-(s₀-ℓ)) ∧
    r-c₀+(g.q*v+χ-(s₀-ℓ))≤3*(g.q*p.W) := by
  have := nominal g t a
  have := length g
  omega

end Machine
end
end GSH.CountClock

