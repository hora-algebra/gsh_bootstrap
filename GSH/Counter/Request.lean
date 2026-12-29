module

public import GSH.Counter.Modes

@[expose] public section

/-!
Order of the independent data in an intended placement. The
mode is chosen from n before the signed core is read. The
upper coefficient split is independent of the core as well.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

namespace Scale
variable (s : Scale)

def mode (n : Int) : Mode :=
  if 0≤s.index n then .ordinary else if 10*s.C≤s.stack n then .borrow else .tiny

def ask (n : Int) := if s.mode n=.ordinary then s.comparison n else 0
def quota (n : Int) := if s.mode n=.ordinary then s.theta n else 0

def leftCost (n u : Int) := if s.mode n=.tiny then 0 else 10*u
def rightCost (n v : Int) :=
  if s.mode n=.ordinary then s.check n+10*v+s.Q/2
  else if s.mode n=.borrow then s.stack n-10*(s.weight n-v)
  else s.stack n

def front (n u x a : Int) : Face := ⟨u,s.leftCost n u,x,a⟩
def back (n v y b : Int) : Face := ⟨v,s.rightCost n v,y,b⟩

theorem modeOrd (n : Int) : s.mode n=.ordinary ↔ 0≤s.index n := by
  unfold mode
  split
  · simp_all
  · split <;> simp_all

theorem ordinary (n : Int) : s.mode n=.ordinary ↔ 0≤s.theta n := by
  rw [s.modeOrd,theta,Int.le_ediv_iff_mul_le s.compPos,Int.zero_mul]

theorem quota_nonneg (n : Int) : 0≤s.quota n := by
  unfold quota
  split
  · exact (s.ordinary n).mp ‹_›
  · omega

theorem desired (n : Int) : Digit s.J (s.ask n) := by
  unfold ask
  split
  · exact s.comparable n
  · exact ⟨Int.le_refl _,s.compPos⟩

theorem expansion (n : Int) (_wide : 20*s.C≤n) :
    s.stack n=s.leftCost n u+s.rightCost n (s.weight n-u)+s.Q*(s.ask n+s.J*s.quota n) := by
  unfold leftCost rightCost ask quota
  cases e : s.mode n
  · have h : s.comparison n+s.J*s.theta n=s.index n := Int.emod_add_mul_ediv ..
    have hl : s.check n+s.Q*s.index n=s.stack n-10*s.weight n-s.Q/2 := Int.emod_add_mul_ediv ..
    simp only [h,↓reduceIte,reduceCtorEq]
    omega
  · simp; omega
  · simp

theorem placement (n u x a y b z : Int) (wide : 20*s.C≤n) (digits : x+y=s.ask n)
    (tops : a+b+z*s.Z=s.quota n) :
    (s.front n u x a).sum s (s.back n (s.weight n-u) y b) z=n := by
  have h := Face.coords s (s.front n u x a) (s.back n (s.weight n-u) y b) z
  rw [Face.pos_sum] at h
  simp only [front,back,Face.group,digits,tops,← s.expansion (u:=u) n wide] at h
  have w : s.weight n+s.M*s.stack n=n-20*s.C := Int.emod_add_mul_ediv ..
  simp only [front,back]
  omega

theorem stack_pos (n : Int) (wide : 20*s.C≤n) :
    0≤s.stack n := Int.ediv_nonneg (by omega) (Int.le_of_lt s.mp)

theorem exceptional (n : Int) (wide : 20*s.C≤n) (e : s.mode n≠.ordinary) :
    -s.Q≤s.delta n ∧ s.delta n<0 := by
  have h : s.index n<0 := Int.lt_of_not_ge (fun h => e ((s.modeOrd n).mpr h))
  rw [index,Int.ediv_lt_iff_lt_mul s.qp] at h
  have := s.stack_pos n wide
  have := s.cp
  have := s.gate.middle
  have := s.gate.high
  obtain ⟨l,u⟩ := s.remainder n
  unfold delta at *
  omega

theorem borrow (n : Int) (e : s.mode n=.borrow) : 10*s.C≤s.stack n := by
  unfold mode at e
  split at e
  · contradiction
  · split at e <;> simp_all

theorem tiny (n : Int) (e : s.mode n=.tiny) : s.stack n<10*s.C := by
  unfold mode at e
  split at e
  · contradiction
  · split at e <;> simp_all

end Scale
end GSH.Counter

