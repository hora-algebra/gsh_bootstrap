module

public import GSH.Ages.Offset

@[expose] public section

/-!
Small residual tests from one value of the bottom modulus,
two comparison flags and one top decision. In particular the
signed count -1 is distinguished from an ordinary small top.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


namespace Core
variable (c : Core s)

theorem residual (n : Int) (l : 0≤r) (h : r<s.W) :
    n%s.period=r ↔
      (neut s n=980 ∧ c.floorEdge n ∧ n%s.W=r) ∧
      s.check n=(-1-10*(s.M-20*s.C+r)-s.Q/2)%s.Q ∧
      s.comparison n=s.J-1 ∧ s.stage n=s.Z-1 := by
  have : r<s.period := Int.lt_of_lt_of_le h (Int.le_of_dvd s.periodPos s.controls)
  obtain ⟨a,_,b,_,d,_,g⟩ := s.small_coordinate l h
  have j := s.periodic n r
  rw [Int.emod_eq_of_lt l this,a,b,d,g,c.tiny n l h] at j
  exact j

theorem tiny_padded (n : Int) (on : 200≤s.theta n)
    (h : n%s.period<s.W) : s.period≤n := by
  have := s.cp
  have := s.wc
  have large := s.enough n on
  by_cases e : s.period≤n
  · exact e
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

end Core

namespace Face
variable {f g : Face} {p : Bool} {m₀ : Mode}

theorem HighL.signal (h : f.HighL s m₀) (l : -s.C≤t) (u : t≤s.C) :
    s.index (f.age s+t)+1=f.l := by
  have choice : f.a=10*f.u ∨ f.a=0 := by
    have := h.ok
    cases m₀ <;> simp [leftOK] at this <;> omega
  have target : f.age s=10*s.C+f.u+s.M*f.a+s.M*s.Q*f.l := by
    simp only [age,pos,h.zero,Int.mul_zero,Int.add_zero,Scale.step]
  exact s.gate.stable (f.age s) target ⟨h.start,h.finish⟩ choice ⟨l,u⟩

theorem shift_near (s : Scale) (x : Int) :
    0≤s.index x+1-(P s x).pos s ∧ s.index x+1-(P s x).pos s≤1 := by
  rw [pPos]
  exact s.gate.side x

theorem Match.stage (h : Match s m₀ f g) (z : Int) :
    s.stage (f.sum s g z)=if m₀=.ordinary then (f.top+g.top)%s.Z else s.Z-1 := by
  rw [Scale.stage,h.top]
  split
  · rw [group,Int.add_mul_emod_self_right]
  · have := s.zp
    exact ((Int.ediv_emod_unique (q:=z-1) s.turns).mpr
      ⟨by rw [Int.mul_sub,Int.mul_one,Int.mul_comm s.Z z];omega,by omega,by omega⟩).2

theorem Match.passive (h : Match s m₀ f g) (l : f.HighL s m₀) (u : g.HighR s true m₀)
    (z : Int) (b : Table s D E) :
    b.read (f.sum s g z)=Status.blank := by
  have k : 0≤g.top ∧ g.top≤85 := u.range
  have := s.zp
  have j := h.stage z
  rw [l.zero,Int.zero_add,Int.emod_eq_of_lt k.1 (by omega)] at j
  rw [Table.read,ite_eq_right]
  unfold Table.openAt
  split at j <;> omega

end Face
end GSH.Counter

