module

public import GSH.Remains.Small

@[expose] public section

/-! Long retained counts suppress all exceptional stamps
and may only change the exponent of the interior power. -/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom
variable {A : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {p q : Geom.Plan} {d e j m x y : Nat}


theorem plain (a : p.Good K) (large : 20*g.d+K.τ₀+1≤d)
    (ret : d≤remain K p) :
    p.chosen K=p.w ∧ p.stamp K=false ∧ p.extra K=false ∧
    d-6*g.d≤p.copies K := by
  have := a.trim
  have := a.del_ends
  have := a.v_bounds
  have t : p.e K+d-6*g.d≤p.w := by
    unfold remain at ret
    unfold Geom.Plan.e
    omega
  have m : K.τ₀≤p.m K := by unfold Geom.Plan.m;omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [Geom.Plan.chosen,ite_eq_left m,Nat.max_eq_left (by omega)]
    split <;> rfl
  · simp [Geom.Plan.stamp,Nat.not_lt.mpr m]
  · rw [Geom.Plan.extra,decide_eq_false_iff_not]
    rintro ⟨_,z,b,_⟩
    rw [retained K p z] at ret
    have := Nat.le_mul_of_pos_right (p.n%g.period) a.positive
    omega
  · unfold Geom.Plan.copies;omega


namespace Controls
variable (h : Controls K d p q)
include h

theorem preliminary :
    p.n-p.chosen K=q.n-q.chosen K ∧ p.stamp K=q.stamp K ∧ p.extra K=q.extra K := by
  rcases h.two with ⟨z,v,u⟩|⟨a,b⟩
  · exact h.small z v u
  obtain ⟨e,k,u,_⟩ := plain h.a h.large a
  obtain ⟨r,s,v,_⟩ := plain h.b h.large b
  rw [e,r,k,s,u,v]
  exact ⟨h.end₁,rfl,rfl⟩

end Controls
end GSH.Fixture

