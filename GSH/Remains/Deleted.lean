module

public import GSH.Remains.Consistent
public import GSH.Mixed.Geom.Spelling

@[expose] public section

/-! When the two copies of the frame include product stamps,
their deleted powers both exceed the transient and consist
of full turns of the same primitive word. -/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom
variable {A : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {p q : Geom.Plan} {d e j m x y : Nat}

namespace Controls
variable (h : Controls K d p q)
include h

open Avoider
variable {M V : Type} {T : Action A M V}

theorem powers (sat : Geom.Stable T K) (u : Word A) (tag : p.stamp K) :
    T.prod (power u (p.del K))=T.prod (power u (q.del K)) := by
  have tag' := h.preliminary.2.1.symm.trans tag
  have i := p.del_divides K
  have j := q.del_divides K
  have a := Nat.le_of_dvd (of_decide_eq_true tag).1 i
  have b := Nat.le_of_dvd (of_decide_eq_true tag').1 j
  have v : K.τ₀≤g.period := by
    have := K.scales
    have := K.margins
    omega
  rw [←sat u _ _ (Nat.le_trans v a) j,Nat.add_comm,sat u _ _ (Nat.le_trans v b) i]

end Controls
end GSH.Fixture

