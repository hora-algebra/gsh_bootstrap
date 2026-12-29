module

public import GSH.CountClock.Receipt

@[expose] public section

/-!
All real arms, including the signed short edge and an
unshifted extra right. Their checks are independent. A
real short left is bounded by the early short allowance.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}


inductive Sender (M : Machine p D U c)
| short (v : Int)
| long (l : M.Arm)

inductive Receiver (M : Machine p D U c)
| short (v : Int)
| long (w : M.Arm)
| extra (v : Int)

namespace Sender
variable {a : M.Sender}

def face : M.Sender → Face
| .short x => Face.short M.s x
| .long l => l.face
def age (a : M.Sender) := a.face.age M.s
def digits : M.Sender → M.Vector
| .short _ => fun _ => 0
| .long l => l.digits
def slot : M.Sender → Option M.T
| .short _ => none
| .long l => some l.tag
def inc : M.Sender → Option D
| .short _ => none
| .long l => Compare.ldata (p.label (M.name l.tag))
def valid : M.Sender → Prop
| .short x => -1≤x ∧ x≤p.Z
| .long l => M.Left l

theorem literal (M : Machine p D U c) (x : Int) : (short (M:=M) x).age=x :=
  Face.short_age M.s x

theorem limit (h : valid (short (M:=M) x)) : (Face.short M.s x).shortLeft M.s :=
  Face.short_left h.1 (Int.le_trans h.2 (Int.le_trans (Int.le_of_lt p.large.1) M.s.wc))

theorem bound (h : a.valid) : a.face.L M.s := by
  cases a with
  | short x => exact (limit h).bound.1
  | long l => exact Left.bound h

theorem range (h : a.valid) : M.window.cells.range a.digits := by
  cases a with
  | short x =>
    intro s
    have u := M.window.cells.pos s
    change Signed _ 0
    unfold Signed;omega
  | long l => exact M.window.signedL (Left.localize h).1

theorem digit (h : a.valid) : M.window.enc a.digits=a.face.l := by
  cases a with
  | short x => exact M.window.zero
  | long l => exact Left.comp h
end Sender

namespace Receiver
variable {b : M.Receiver}

def face : M.Receiver → Face
| .short x => Face.short M.s x
| .long l => l.face
| .extra x => Face.P M.s x

def age (a : M.Receiver) := a.face.age M.s

def digits : M.Receiver → M.Vector
| .short _ => fun _ => 0
| .long l => l.digits
| .extra y => M.window.dec (Face.P M.s y).l

def slot : M.Receiver → Option M.T
| .short _ | .extra _ => none
| .long l => some l.tag

def inc : M.Receiver → Option E
| .short _ | .extra _ => none
| .long l => Compare.rdata (p.label (M.name l.tag))

def valid : M.Receiver → Prop
| .short x => 0≤x ∧ x≤50*M.s.C
| .long l => M.Right l
| .extra y => 0≤y ∧ y≤1500*M.s.base ∧ p.bottom.band y ∧ M.window.useful M.s y

theorem literal (M : Machine p D U c) (y : Int) : (short (M:=M) y).age=y :=
  Face.short_age M.s y
theorem other (M : Machine p D U c) (y : Int) : (extra (M:=M) y).age=y :=
  Face.pAge M.s y

theorem limit (h : valid (short (M:=M) y)) : (Face.short M.s y).shortRight M.s :=
  Face.short_right h.1 h.2

theorem bound (h : b.valid) : b.face.R M.s := by
  cases b with
  | short y => exact (limit h).bound.1
  | long w => exact Right.bound h
  | extra y => exact Face.pBound _ _

theorem range (h : b.valid) : M.window.cells.range b.digits := by
  cases b with
  | short y =>
    intro s
    have u := M.window.cells.pos s
    change Signed _ 0
    unfold Signed;omega
  | long w => exact M.window.signedR (Right.localize h).1
  | extra y =>
    intro s
    obtain ⟨f,k⟩ := M.window.cells.reading (Face.P M.s y).l s
    change Signed _ (M.window.cells.dec (Face.P M.s y).l s)
    unfold Signed;omega

theorem digit (h : b.valid) : M.window.enc b.digits=b.face.l := by
  cases b with
  | short y => exact M.window.zero
  | long w => exact Right.comp h
  | extra y =>
    exact M.window.cells.calculate
      (Ordinary.rem M.s.compPos ((y-10*M.s.C)/M.s.step))

theorem blank (h : b.valid) (n : b.slot=none) :
    M.window.book.passes b.digits 100 ∧ -1≤b.face.top ∧ b.face.top≤1500 := by
  cases b with
  | short y =>
    exact ⟨Compare.Book.passes.zero _,show (-1:Int)≤0 by decide,
      show (0:Int)≤1500 by decide⟩
  | extra y => exact ⟨(M.window.short (a:=M.s) rfl y).mpr h.2.2.2,
      Face.pRange h.1 h.2.1⟩
  | long w => cases n

end Receiver

end Machine
end
end GSH.CountClock

