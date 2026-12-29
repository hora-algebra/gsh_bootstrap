module

public import GSH.Ages.Opposite

@[expose] public section

/-!
The exposed ages in a genuine single incidence never make
a whole pad by themselves, also at the two unlike endpoints
of a physical chain.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


namespace Face
variable {f g : Face}
variable {I : Type} {r₀ : Marks I s.Z} {i : I} {d : Bool}

theorem L.under (l : f.L s) (r : g.R s) (e : f.top+g.top≤s.Z-4) :
    f.age s+g.age s<s.period := by
  have h := (l.closeTwo r 0).2
  rw [group,Int.zero_mul,Int.add_zero,sum,Int.zero_mul,Int.add_zero] at h
  exact Int.lt_of_lt_of_le (s.bounds _).2
    (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt s.basePos))

theorem U.under (l : f.U s r₀ i d) (r : g.R s) (e : g.top≤1500) :
    f.age s+g.age s<s.period := by
  have := l.top
  have := s.zp
  exact l.toL.under r (by omega)

theorem V.under (r : g.V s r₀ i d) (l : f.L s) (e : f.top≤1500) :
    f.age s+g.age s<s.period := by
  have := r.top
  have := s.zp
  exact l.under r.toR (by omega)

end Face
end GSH.Counter

