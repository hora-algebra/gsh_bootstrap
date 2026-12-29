module

public import GSH.Counter.Turns

@[expose] public section

/-!
Unilateral numerical hypotheses for all four long arms.
These predicates deliberately do not include any shared-seam
truths, low pronouncements, or consistency assertions.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


namespace Face
variable {f g : Face}
variable {I : Type} {i : I} {p d : Bool} {m₀ : Mode} {r₀ : Marks I s.Z}

structure U (s : Scale) (r₀ : Marks I s.Z) (i : I) (d : Bool) (f : Face)
    : Prop extends L s f where
  neutral : 100*s.C≤f.u
  ok : f.leftOK .ordinary
  mark : r₀.left d i f.top

structure V (s : Scale) (r₀ : Marks I s.Z) (i : I) (d : Bool) (g : Face)
    : Prop extends R s g where
  ok : g.rightOK s .ordinary
  mark : r₀.right d i g.top

structure HighL (s : Scale) (m₀ : Mode) (f : Face)
    : Prop extends L s f where
  start : 0≤f.u
  finish : f.u<s.C
  comp0 : 0≤f.l
  ok : f.leftOK m₀
  zero : f.top=0

structure HighR (s : Scale) (p : Bool) (m₀ : Mode) (g : Face)
    : Prop extends R s g where
  start : -2*s.C<g.u
  comp0 : 0≤g.l
  ok : g.rightOK s m₀
  range : if p then 0≤g.top ∧ g.top≤85 else 51≤g.top ∧ g.top≤1500

theorem HighL.span (h : f.HighL s m₀) : 8*s.C≤f.age s ∧ f.age s<2*s.base := by
  have := Int.mul_nonneg (Int.le_of_lt s.mp) h.nonneg
  have := Int.mul_nonneg (Int.le_of_lt s.stepPos) h.comp0
  have := h.start
  have := s.cp
  have up := h.toL.age_bound.2
  rw [h.zero] at up
  constructor
  · simp only [age,pos,h.zero,Int.mul_zero,Int.add_zero];omega
  · exact up

theorem HighR.top (h : g.HighR s p m₀) : 0≤g.top ∧ g.top≤1500 := by
  have := h.range
  split at this <;> omega

theorem HighR.span (h : g.HighR s p m₀) : 8*s.C<g.age s ∧ g.age s<1502*s.base := by
  have := Int.mul_nonneg (Int.le_of_lt s.mp) h.nonneg
  have c := Int.mul_nonneg (Int.le_of_lt s.compPos) h.top.1
  have := Int.mul_nonneg (Int.le_of_lt s.stepPos) (Int.add_nonneg h.comp0 c)
  have := h.start
  have := s.cp
  constructor
  · unfold age pos;omega
  · exact Int.lt_of_lt_of_le h.toR.age_bound.2
      (Int.mul_le_mul_of_nonneg_right (by have := h.top.2;omega) (Int.le_of_lt s.basePos))

theorem HighR.plain (h : g.HighR s p m₀) (except : m₀≠.ordinary) : p=true := by
  have := h.ok
  have := h.range
  cases p <;> cases m₀ <;> simp [rightOK] at * <;> omega

theorem U.top (h : f.U s r₀ i d) :
    100≤f.top ∧ 100*f.top≤43*s.Z := r₀.total_left s.zp h.mark

theorem V.top (h : g.V s r₀ i d) :
    100≤g.top ∧ 100*g.top≤60*s.Z := r₀.total_right s.zp h.mark

theorem R.range (h : f.R s) (lo hi : Int) (lower : lo≤f.top) (upper : f.top≤hi) :
    (lo-2)*s.base<f.age s ∧ f.age s<(hi+2)*s.base := by
  have p := Int.le_of_lt s.basePos
  exact ⟨Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (by omega) p) h.age_bound.1,
    Int.lt_of_lt_of_le h.age_bound.2 (Int.mul_le_mul_of_nonneg_right (by omega) p)⟩

theorem U.span (h : f.U s r₀ i d) :
    98*s.base<f.age s ∧ f.age s<(s.Z+2)*s.base := by
  have := h.top
  have := s.zp
  exact h.toL.right.range 100 s.Z (by omega) (by omega)

theorem V.span (h : g.V s r₀ i d) :
    98*s.base<g.age s ∧ g.age s<(s.Z+2)*s.base := by
  have := h.top
  have := s.zp
  exact h.toR.range 100 s.Z (by omega) (by omega)

end Face
end GSH.Counter

