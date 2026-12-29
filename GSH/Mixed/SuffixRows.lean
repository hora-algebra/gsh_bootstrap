module

public import GSH.Mixed.SameRows

@[expose] public section

/-!
Preservation of all tests except those on the newly supplied
past rows. Only the application at i needs to know its goal.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section

variable {K Y V : Type} {p : Param} {A : FrameTimes} {T : Beacon.Tables p}
    {B C : Booklet p K Y V} {i j x m n : Nat}

namespace Match
variable (a : Match B C x)
include a

theorem weak (h : 0<i) (k : 0<j) :
    B.WeakRefusal A (x+i) (x+j) ↔ C.WeakRefusal A i j := by
  rw [WeakRefusal,WeakRefusal,WeakNear,WeakNear,a.front h,a.front k,
    a.late k h,a.last_entry k,a.late h (room k),a.notice _ k]

theorem future (h : 0<i) (g : SameGoal B C x i) (k : 0<j) :
    B.FutureRefusal A T (x+i) (x+j) ↔ C.FutureRefusal A T i j := by
  unfold FutureRefusal Hidden exempt expires sign
  have e : (B.notice (x+i)).life=(C.notice i).life := by rw [a.notice _ h]
  rw [a.last_entry h,a.front h,a.front k,a.late k (room h),g.pos,
    g.terminal,g.general,Nat.add_assoc,a.equal (Nat.succ_pos _) k,
    Nat.add_lt_add_iff_left,Nat.add_le_add_iff_left,e]
  have d := a.late k (room (C:=C) h) (C.notice i).life
  rw [Nat.not_lt,d,Nat.not_lt,a.notice _ h,a.notice _ k]

theorem residual (h : 0<i) (g : SameGoal B C x i)
    (free : ∀ j, j≤x → (B.notice j).present → ¬B.WeakRefusal A (x+i) j) :
    B.Rest A T (x+i) ↔ C.Rest A T i := by
  rw [Rest,Rest,a.ready h g]
  apply and_congr Iff.rfl

  constructor
  · intro u j p
    by_cases e : 0<j
    · have d := u _ ((a.visible e).mpr p)
      rw [a.weak h e,a.future h g e] at d
      exact d
    have z : j=0 := by omega
    subst j
    refine ⟨fun b => C.installed (C.slot.mp b.1.2.1),fun f => ?_⟩
    exact Nat.not_lt_zero _ f.1
  intro u j p
  by_cases z : j≤x
  · refine ⟨free j z p,fun f => ?_⟩
    have := f.1
    have := B.forward (x+i)
    omega
  let y := j-x
  have e : 0<y := by unfold y;omega
  have k : j=x+y := by unfold y;omega
  rw [k,a.weak h e,a.future h g e]
  rw [k,a.visible e] at p
  exact u _ p

end Match
end
end GSH.Mixed.Hot.Booklet
