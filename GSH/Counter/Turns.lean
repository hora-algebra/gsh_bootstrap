module

public import GSH.Counter.Marks

@[expose] public section

/-!
The numerical top split and pad count for a desired low offer.
The far-mode digit veto is tested on the right, after the
primary has been fixed and the core has been covered.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mix
variable {I : Type} {Z : Int}

namespace Marks

variable (r₀ : Marks I Z)
def left (far : Bool) (i : I) (μ : Int) :=
  if far then μ=r₀.mu i else 100≤μ ∧ 100*μ≤35*Z

def right (far : Bool) (i : I) (ν : Int) :=
  if far then 23*Z<100*ν ∧ 100*ν<60*Z ∧ ¬r₀.veto i ν
  else 100≤ν ∧ 100*ν≤35*Z

theorem total_left {far : Bool} {i : I} (p : 10000000≤Z) (h : r₀.left far i a) :
    100≤a ∧ 100*a≤43*Z := by
  have := r₀.lower i
  have := r₀.upper i
  cases far <;> simp [left] at h <;> omega

theorem total_right {far : Bool} {i : I} (p : 10000000≤Z) (h : r₀.right far i b) :
    100≤b ∧ 100*b≤60*Z := by
  cases far <;> simp [right] at h <;> omega

def first (t : Int) (i : I) :=
  if 70*Z-200<100*t then r₀.mu i else t/2

def farAt (Z t : Int) := decide (70*Z-200<100*t)

theorem split (t : Int) (p : 10000000≤Z) (lo : 200≤t) (hi : t≤Z+999)
    (i : I) (okay : ¬r₀.veto i (t-r₀.mu i)) :
    r₀.left (farAt Z t) i (r₀.first t i) ∧
    r₀.right (farAt Z t) i (t-r₀.first t i) ∧
    (1000≤t → 500≤r₀.first t i ∧ 500≤t-r₀.first t i) := by
  have := r₀.lower i
  have := r₀.upper i
  by_cases e : 70*Z-200<100*t
  · simp [left,right,farAt,first,e,okay]; omega
  · simp [left,right,farAt,first,e]; omega

end Marks
namespace Scale
variable (s : Scale)

def pads (n : Int) := if s.theta n<1000 then 0 else (s.theta n-1000)/s.Z
def fold (n : Int) := s.theta n-s.pads n*s.Z

theorem pads_nonneg (n : Int) : 0≤s.pads n := by
  unfold pads
  split
  · omega
  · exact Int.ediv_nonneg (by omega) (Int.le_of_lt s.turns)

theorem folded (n : Int) (h : 200≤s.theta n) :
    200≤s.fold n ∧ s.fold n≤s.Z+999 ∧ (1000≤s.theta n → 1000≤s.fold n) := by
  have := s.zp
  unfold fold pads
  split
  · rw [Int.zero_mul];omega
  · have := Int.emod_add_ediv_mul (s.theta n-1000) s.Z
    obtain ⟨l,r⟩ := Ordinary.rem s.turns (s.theta n-1000)
    omega

theorem folded_sum (n μ : Int) (h : 200≤s.theta n) :
    μ+(s.fold n-μ)+s.pads n*s.Z=s.quota n := by
  rw [quota,ite_eq_left ((s.ordinary n).mpr (by omega)),fold]
  omega

end Scale
end GSH.Counter

