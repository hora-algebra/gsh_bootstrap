module

public import GSH.Counter.Supply

@[expose] public section

/-!
The one-sided test (9.7) recovers an exact tiny exposure. It
also supplies the unique bounded certificate when invoked on
long-tag agreements. The exceptional tiny mode needs no
checksum value, even in the presence of whole pads.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mix
variable {I : Type} {i : I} {d : Bool} {r₀ : Marks I s.Z}
    {f g : Face} {T : Int}

namespace Scale
variable (s : Scale)

def detects (T n y : Int) :=
  80*s.C≤s.weight n ∧ s.weight n<160*s.C ∧
  (s.check n+s.Q/2)%s.Q=(-10*(y-10*s.C))%s.Q ∧
  0≤y ∧ y≤50*s.C ∧ y%T=n%T

private theorem apart {x y : Int} (same : x%s.Q=y%s.Q)
    (l : -s.Q<x-y) (r : x-y<s.Q) : x=y := by
  have q := s.qp
  obtain ⟨k,e⟩ := Residues.difference same
  rcases Int.lt_trichotomy k 0 with h|h|h
  · have := Int.mul_le_mul_of_nonneg_right (show k≤ -1 by omega) (Int.le_of_lt q)
    rw [Int.neg_mul,Int.one_mul] at this
    omega
  · rw [h,Int.zero_mul] at e;omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1≤k by omega) (Int.le_of_lt q)
    rw [Int.one_mul] at this
    omega

theorem unique (dx : s.detects T n x) (dy : s.detects T n y) : x=y := by
  obtain ⟨_,_,a,b,c,_⟩ := dx
  obtain ⟨_,_,d,e,f,_⟩ := dy
  have := s.gate.middle
  have := s.gate.high
  have := s.cp
  have := s.apart (a.symm.trans d) (by omega) (by omega)
  omega

theorem tiny_false (h : Face.Match s .tiny f g) (T z y : Int) :
    ¬s.detects T (f.sum s g z) y := by
  rintro ⟨a,b,c,d,e,_⟩
  rw [h.weight] at a b
  rw [Face.check,h.drum,Int.emod_add_emod] at c
  have f₀ := h.left
  have g₀ := h.right
  simp only [Face.leftOK,Face.rightOK] at f₀ g₀
  have := h.ri.nonneg
  have := s.gate.middle
  have := s.gate.high
  have := s.cp
  have := s.apart c (by omega) (by omega)
  omega

theorem short_false {Y : Int} (tiny : y≤Y) (h : s.detects T n y)
    (p : 0<T) (notSmall : Y<n%T) : False := by
  have := Int.emod_eq_of_lt h.2.2.2.1
    (show y<T by have := Int.emod_lt_of_pos n p; omega)
  have := h.2.2.2.2.2
  omega

theorem detect_reduce {n y : Int} (div : T∣s.period) (z : Int) :
    s.detects T (n+z*s.period) y ↔ s.detects T n y := by
  have move (a b c : Int) : a+b-c=a-c+b := by omega
  let r := z*s.Z*s.J
  have e : z*s.period=s.M*(s.Q*r) := by unfold r period base step;grind
  have w : s.weight (n+z*s.period)=s.weight n := by
    rw [weight,move,e,Int.add_mul_emod_self_left];rfl
  have t : s.check (n+z*s.period)=s.check n := by
    rw [check,delta,w,stack,move,e,
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.mp),
      move,move,Int.add_mul_emod_self_left]
    rfl
  have d : (n+z*s.period)%T=n%T :=
    Residues.down (Int.add_mul_emod_self_right n z s.period) div
  rw [detects,w,t,d];rfl

end Scale

theorem Face.U.detect (h : f.U s r₀ i d) (v : g.shortRight s)
    (T z : Int) (div : T∣s.period) (left : f.age s%T=0) :
    s.detects T (f.sum s g z) (g.age s) := by
  obtain ⟨e,l,r⟩ := v
  have eq : g.u=g.age s-10*s.C ∧ g.a=0 := by
    rw [e,short_age];exact ⟨rfl,rfl⟩
  have := h.neutral
  have := h.neck
  have := s.cp
  have := s.gate.middle
  have h₁ : Digit s.M (f.u+g.u) := by unfold Digit;omega
  have h₂ : f.a=10*f.u := h.ok
  have h₃ : (f.sum s g z)%T=g.age s%T := by
    rw [sum,Residues.down (Int.add_mul_emod_self_right _ _ s.period) div,
      Int.add_emod,left,Int.zero_add,Int.emod_emod]
  unfold Scale.detects
  rw [weight,Int.emod_eq_of_lt h₁.1 h₁.2,check,Int.emod_add_emod]
  refine ⟨by omega,by omega,?_,l,r,h₃.symm⟩
  rw [drum,carry,Int.emod_eq_of_lt h₁.1 h₁.2,Int.ediv_eq_zero_of_lt h₁.1 h₁.2]
  congr 1
  omega

end GSH.Counter

