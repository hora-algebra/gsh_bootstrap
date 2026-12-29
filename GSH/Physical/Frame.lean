module

public import GSH.High.Late
public import GSH.Report

@[expose] public section

/-!
The mixed physical interface for trial recursions. Every length
in this file is measured in letters, including the scalar, the
band displacement and the relative caps. E is the common payload
alphabet fixed before construction of the fine clock.
-/
set_option autoImplicit false
namespace GSH.Physical

inductive Role (n : Nat) where
  | ordinary (j : High.Family n)
  | inner
  | outer
  | positive
  deriving DecidableEq

abbrev Info (n : Nat) (E : Type) := Role n × E
abbrev Pair (n : Nat) (E : Type) := Answer (Info n E)

variable {A E : Type} {n k : Nat} {τ x y z D : Int}

/-- On a late band a common offset supplies all guard digits and
the prescribed physical phase. The coordinate x-o is the strict
multiple of T used in the unit-scale proof. -/
def Band (F : High.Frame n τ k) (j : High.Family n) (o x : Int) :=
  (j.late=false → o=0) ∧ 0≤o ∧ o≤(F.lev (j.h.val+1)).G ∧
  F.band j (x-o) ∧ x<(F.lev (j.h.val+1)).W

/-- One possible jump in the extension convention and an ordinary
perturbation of at most 100 letters. -/
def Near (N D x y z : Int) :=
  ∃ j ε : Int, -1≤j ∧ j≤1 ∧ -100≤ε ∧ ε≤100 ∧ z=(x+y+(D*j+ε))%N

structure Frame (A E : Type) (n : Nat) (τ : Int) (k : Nat)
    extends High.Frame n τ k where
  D : Int
  positive : 0<D
  divides : D∣N
  Tag : Type
  tags : Listed Tag
  info : Tag → Info n E
  cert : Tag → Word A
  offset : Tag → Int
  tail : Tag → Bool
  L : Tag → Int → Prop
  R : Tag → Int → Prop
  read : Int → Pair n E
  claim : Tag → Pair n E
  left : ∀ {t x}, L t x → 0≤x ∧ x<N ∧
    ∀ j, (info t).1=.ordinary j → Band toFrame j (offset t) x
  beyond : ∀ {t x}, L t x → (∀ j, (info t).1≠.ordinary j) → (lev n).M<x
  right : ∀ {t y}, R t y → -N<y ∧ y<N
  agree : ∀ {t x y}, L t x → R t y →
    0≤x+y ∧ x+y<N ∧ read (x+y)=claim t ∧ (tail t=true → x+y=D-1)
  stable : ∀ {t x x' y j}, L t x → L t x' → R t y →
    (info t).1=.ordinary j → High.EqualCaps toFrame j.h.val (x+y) (x'+y) x x'
  cross : ∀ {t u x y z}, t≠u → L t x → R u y → Near N D x y z →
    read z=some (info t,info u)

namespace Frame
variable (F : Frame A E n τ k)

/-- A physical trial already satisfying its own arithmetic and
all prescribed shared registration fields. -/
def Offer (t : F.Tag) (x y z : Int) (j : Role n) (e : E) (tail : Bool) :=
  F.info t=(j,e) ∧ F.tail t=tail ∧ F.L t x ∧ F.R t y ∧ x+y=z

end Frame
end GSH.Physical
