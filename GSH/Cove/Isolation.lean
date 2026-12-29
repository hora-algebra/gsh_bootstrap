module

public import GSH.Cove.Bridge

@[expose] public section

/-!
A left-only closing cannot acquire a new mate if a suffix
is shortened. No assumption is made on its new past or
whether the left-only declaration is soft or hard.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
variable {a a' c c' z z' : PortRef A M V D b Aux d}
    {u v w x t y r t' : Program A M V D b Aux d}
    {f g : Frame A M (Record D M V b Aux) d}

theorem first (yes : a.Known L t) (left : a.kind.left) :
    a.Open L t := by
  refine ⟨yes,?_⟩
  rintro ⟨z,h⟩
  exact Bool.noConfusion (left.symm.trans h.roles.2.2.1)

theorem alone (yes : a.Open L t) (right : a.kind.right) :
    a.Alone L t := by
  refine ⟨yes,?_⟩
  rintro ⟨z,h⟩
  exact Bool.noConfusion (right.symm.trans h.roles.2.1)

theorem lone_left (pos : 0<L)
    (old : ActiveFrame L t u f (v++r)) (newer : ActiveFrame L t' w g v)
    (same : West (name u f) (name w g)) (left : (name u f).kind.left)
    (solo : (name u f).Alone L t) : (name w g).Alone L t' := by
  refine ⟨first (known newer.active newer.valid newer.text) (same.left.symm.trans left),?_⟩
  rintro ⟨z,q⟩
  obtain ⟨c,m,_⟩ := relocate pos newer old same.symm q
  exact solo.2 ⟨c,m⟩

theorem through_last (yes : a.Known L t) (left : a.kind.left)
    (last : a.output=headAt t) (pos : 0<L) : a.Alone L t := by
  refine ⟨first yes left,?_⟩
  rintro ⟨z,h⟩
  have := h.order pos
  have := h.2.1.long
  omega

theorem doubled (yes : a.Known L t) (left : a.kind.left) (right : a.kind.right) :
    a.Own a L t := .inl ⟨alone (first yes left) right,rfl⟩

end Cove
end
end GSH.Fixture

