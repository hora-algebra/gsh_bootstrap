module

public import GSH.Bidding.Pass

@[expose] public section

/-! Signed changes of projected coordinates. All weak-channel
observations retain their payloads and translate the locations. -/
set_option autoImplicit false
namespace GSH.Beacon
open Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}

def Back.shift (q : Int) : Back p → Back p
  | .single h => .single (h+q)
  | .right r v Z => .right (r+q) v Z

def Ahead.shift (q : Int) : Ahead p → Ahead p
  | .single h => .single (h+q)
  | .left l u => .left (l+q) u

def Target.shift (q : Int) : Target p → Target p
  | .first l u h => .first (l+q) u (h+q)
  | .last r v Z h => .last (r+q) v Z (h+q)
  | .pair l r u v Z => .pair (l+q) (r+q) u v Z

def Ports.Item.shift (q : Int) (i : D.Item) : D.Item :=
  ⟨i.goal.shift q,i.onLeft,i.onRight⟩

theorem Back.shift_zero (a : Back p) : a.shift 0=a := by
  cases a <;> simp [shift]
theorem Ahead.shift_zero (a : Ahead p) : a.shift 0=a := by
  cases a <;> simp [shift]
theorem Target.shift_zero (a : Target p) : a.shift 0=a := by
  cases a <;> simp [shift]
theorem Ports.Item.shift_zero (a : D.Item) : a.shift 0=a := by
  simp [shift,Target.shift_zero]

theorem Back.shift_add (a : Back p) (q r : Int) :
    (a.shift q).shift r=a.shift (q+r) := by
  cases a <;> simp [shift,Int.add_assoc]
theorem Ahead.shift_add (a : Ahead p) (q r : Int) :
    (a.shift q).shift r=a.shift (q+r) := by
  cases a <;> simp [shift,Int.add_assoc]
theorem Target.shift_add (a : Target p) (q r : Int) :
    (a.shift q).shift r=a.shift (q+r) := by
  cases a <;> simp [shift,Int.add_assoc]
theorem Ports.Item.shift_add (a : D.Item) (q r : Int) :
    (a.shift q).shift r=a.shift (q+r) := by
  simp [shift,Target.shift_add]

theorem Target.back_shift (a : Target p) (q : Int) : (a.shift q).back=a.back.shift q := by
  cases a <;> rfl
theorem Target.ahead_shift (a : Target p) (q : Int) : (a.shift q).ahead=a.ahead.shift q := by
  cases a <;> rfl
theorem Target.opening_shift (a : Target p) (q : Int) : (a.shift q).opening=a.opening+q := by
  cases a <;> rfl
theorem Target.finish_shift (a : Target p) (q : Int) : (a.shift q).finish=a.finish+q := by
  cases a <;> rfl

theorem Tables.past_shift (U : Tables p) (a : Target p) (m : Back p) (q : Int) :
    U.past (a.shift q) (m.shift q) ↔ U.past a m := by
  have law (x y : Int) : x+q-(y+q)=x-y := by omega
  cases a <;> cases m <;> simp [past,Target.shift,Back.shift,law]

theorem Tables.tests_shift (U : Tables p) (a : Target p) (m : Ahead p) (q : Int) :
    U.tests (a.shift q) (m.shift q) ↔ U.tests a m := by
  have law (x y : Int) : x+q-(y+q)=x-y := by omega
  cases a <;> cases m <;> simp [tests,Target.shift,Ahead.shift,law]

end
end GSH.Beacon
