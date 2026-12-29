module

public import GSH.Remains.Scope

@[expose] public section

/-! Simultaneous decision in the small-retained case. -/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom
variable {A : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {p q : Geom.Plan} {d e j m x y : Nat}

namespace Controls
variable (h : Controls K d p q)
include h

theorem symm : Controls K d q p :=
  ⟨h.b,h.a,h.left.symm,h.pitch.symm,h.end₁.symm,h.end₂.symm,h.near.symm,
    h.flags.symm,h.trim.symm,h.stage.symm,h.large,h.later,h.after,fun u a => (h.narrow u a).symm⟩

theorem one (small : remain K p<d) :
    0<p.del K ∧ 0<q.del K ∧ remain K p=remain K q := by
  have a := h.after
  have pos : 0<p.del K := by unfold remain at small;omega
  have eq := retained K p pos
  rw [eq] at small
  have eq' := (h.narrow _ small).mp rfl
  have z := (deleted K p small h.after).mp pos
  have pos' : 0<q.del K := by
    apply (deleted K q (by rwa [eq']) h.later).mpr
    rw [eq',←h.stage,←h.left]
    exact z
  exact ⟨pos,pos',eq.trans (eq'.symm.trans (retained K q pos').symm)⟩

theorem two :
    (0<p.del K ∧ 0<q.del K ∧ remain K p=remain K q) ∨
    (d≤remain K p ∧ d≤remain K q) := by
  by_cases t : remain K p<d
  · exact .inl (h.one t)
  by_cases v : remain K q<d
  · obtain ⟨a,b,e⟩ := h.symm.one v
    exact .inl ⟨b,a,e.symm⟩
  exact .inr ⟨by omega,by omega⟩

end Controls
end GSH.Fixture

