import GSH.Remains.Two

/-! In the short-retained case the two stamped records and
the exact retained powers are forced, letter for letter. -/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom
variable {A : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {p q : Geom.Plan} {d e j m x y : Nat}

namespace Controls
variable (h : Controls K d p q)
include h

theorem cap (u : remain K p=remain K q) :
    p.n-p.cap K=q.n-q.cap K ∧ p.m K=q.m K := by
  have := h.a.del_ends
  have := h.b.del_ends
  have := h.a.ordered
  have := h.b.ordered
  have := h.end₂
  have := h.left
  unfold remain at u
  unfold Geom.Plan.m
  unfold Geom.Plan.cap
  simp only [Geom.Plan.e] at *
  split <;> split <;> omega

theorem small (z : 0<p.del K) (v : 0<q.del K) (u : remain K p=remain K q) :
    p.n-p.chosen K=q.n-q.chosen K ∧
    p.stamp K=q.stamp K ∧ p.extra K=q.extra K := by
  obtain ⟨a,b⟩ := h.cap u
  refine ⟨?_,?_,?_⟩
  · rw [Geom.Plan.chosen,Geom.Plan.chosen,if_neg (Nat.ne_of_gt z),if_neg (Nat.ne_of_gt v),b]
    have := h.end₁
    have := h.left
    have := h.a.del_ends
    have := h.b.del_ends
    unfold remain at u
    simp only [Geom.Plan.e] at *
    split <;> omega
  · simp only [Geom.Plan.stamp,z,v,b]
  · rw [retained K p z,retained K q v] at u
    simp only [Geom.Plan.extra,z,v,h.pitch,u,h.near]

end Controls
end GSH.Fixture

