module

public import GSH.Counter.Keep

@[expose] public section

/-!
Simultaneous availability of the tops and the two exceptional
modes. Availability is parametrized by the signed summands
provided by the clock and comparison digits.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

variable {I : Type} {r₀ : Marks I s.Z} {i : I}

namespace Scale
variable (s : Scale)

def plain (n : Int) := decide (s.theta n<80)

theorem high (n u x y : Int) (wide : 30*s.C≤n) (short : s.theta n<1000)
    (pos : 0≤u) (small : u<s.C) (lx : 0≤x) (ly : 0≤y)
    (digits : x+y=s.ask n) :
    let f := s.front n u x 0
    let g := s.back n (s.weight n-u) y (s.quota n)
    f.HighL s (s.mode n) ∧ g.HighR s (s.plain n) (s.mode n) ∧
    Face.Match s (s.mode n) f g ∧ f.age s+g.age s=n := by
  have := s.cp
  have w : 20*s.C≤n := by omega
  obtain ⟨a,b⟩ := s.desired n
  have := s.jp
  have h := s.obtainMatch n u x y 0 (s.quota n) w pos (by omega) (by omega)
    (by omega) (by omega) (by omega) digits (by
      intro e; simp [ask,quota,e] at *;omega)
  refine ⟨⟨h.le,pos,small,lx,h.left,rfl⟩,⟨h.ri,?_,ly,h.right,?_⟩,h,?_⟩
  · obtain ⟨l,_⟩ := s.remainder n
    simp only [back];omega
  · by_cases e : s.mode n=.ordinary
    · have t := (s.ordinary n).mp e
      simp only [back,plain,quota,e,↓reduceIte,decide_eq_true_eq]
      split <;> omega
    · have t : s.theta n<0 := Int.lt_of_not_ge fun t => e ((s.ordinary n).mpr t)
      simp [back,plain,quota,e,show s.theta n<80 by omega]
  · have h₁ := s.placement n u x 0 y (s.quota n) 0 w digits (by simp)
    simpa [Face.sum] using h₁

theorem enough (n : Int) (h : 200≤s.theta n) : 20*s.C≤n := by
  have mbase := Int.le_of_dvd s.basePos (Int.dvd_trans s.center s.units)
  have := s.gate.middle
  have b := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.basePos)
  have := s.cp
  have := (s.bounds n).1
  omega

end Scale

namespace Marks
variable (r₀ : Marks I s.Z)

theorem low (n u x y : Int) (i : I) (wide : 200≤s.theta n)
    (pos : 100*s.C≤u) (small : u<101*s.C)
    (lx : -s.J<x) (ux : x<s.J) (ly : -s.J<y) (uy : y<s.J)
    (digits : x+y=s.ask n)
    (okay : ¬r₀.veto i (s.fold n-r₀.mu i)) :
    let d := farAt s.Z (s.fold n)
    let a := r₀.first (s.fold n) i
    let f := s.front n u x a
    let g := s.back n (s.weight n-u) y (s.fold n-a)
    f.U s r₀ i d ∧ g.V s r₀ i d ∧ Face.Match s .ordinary f g ∧
    f.sum s g (s.pads n)=n ∧
    (1000≤s.theta n → 490*s.base<f.age s ∧ 490*s.base<g.age s ∧
                      490<f.top ∧ 490<g.top) := by
  have := s.cp
  obtain ⟨l,r,t⟩ := s.folded n wide
  obtain ⟨h₁,h₂,h₃⟩ := r₀.split _ s.zp l r i okay
  have e := (s.ordinary n).mpr (show 0≤s.theta n by omega)
  have h := s.obtainMatch n u x y (r₀.first (s.fold n) i)
    (s.fold n-r₀.first (s.fold n) i) (s.enough n wide) (by omega)
    small lx ux ly uy digits (by simp [e])
  rw [e] at h
  refine ⟨⟨h.le,pos,h.left,h₁⟩,⟨h.ri,h.right,h₂⟩,h,
    s.placement n u x _ y _ _ (s.enough n wide) digits (s.folded_sum n _ wide),?_⟩
  intro large
  obtain ⟨m,p⟩ := h₃ (t large)
  have q := Int.le_of_lt s.basePos
  refine ⟨Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right ?_ q) h.le.age_bound.1,
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right ?_ q) h.ri.age_bound.1,?_,?_⟩ <;>
      simp only [Scale.front,Scale.back] <;> omega

end Marks
end GSH.Counter

