module

public import GSH.Mixed.Geom.Slide

@[expose] public section

/-! A unilateral predicate may use an unbounded mathematical
witness for membership in a bounded set of ordinary words.
A left witness binds the incoming name on its own factor. A
right witness places no constraint on the preceding name. -/
set_option autoImplicit false
namespace GSH.Mixed.Trial
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α V I : Type} {g : RawScale} {R : Raw α g}
    {w u z t : Word α} {p q h v : Nat} {a : Region}
    {i : V ⊕ I} {l r : I}


structure Cut (α : Type) where
  word : Word α
  a : Nat
  b : Nat
  front : Nat
  side : Hand
  order : a≤b
  before : b<word.length
  low : b≤front
  high : front≤word.length

namespace Cut
variable (l : Cut α)

def right (last : Bool) (w : Word α) : Prop :=
  if last then w=l.word.drop l.b else
    ∃ v, l.b<v ∧ l.front≤v ∧ v<l.word.length ∧ w=part l.word l.b v

def place (R : Raw α g) (a : Region) (l : Cut α) : Prop :=
  R.Placement l.word a l.a l.b ∧ l.side=a.hand ∧ l.front≤a.need g l.word.length

def apply (w : Word α) := l.word.take l.b++w

@[simp] theorem anchor (w : Word α) : (l.apply w).drop l.b=w := by
  have eq : (l.word.take l.b).length=l.b := by rw [List.length_take,Nat.min_eq_left
    (Nat.le_of_lt l.before)]
  exact (congrArg (fun n => (l.apply w).drop n) eq).symm.trans List.drop_left

@[simp] theorem keep : l.apply (l.word.drop l.b)=l.word := List.take_append_drop .. 

end Cut

structure Book (α V I : Type) where
  cut : I → Cut α
  permit : V ⊕ I → I → Prop

namespace Book
variable (J : Book α V I)

def start : V ⊕ I → Nat
  | .inl _ => 0
  | .inr r => (J.cut r).b

def points (w : Word α) (p : Nat) : V ⊕ I → Prop
  | .inl _ => p=0
  | .inr r => (J.cut r).word=w ∧ (J.cut r).b=p

def use (i : V ⊕ I) (l : I) :=
  J.permit i l ∧ J.points (J.cut l).word (J.start i) i ∧ J.start i<(J.cut l).a

def tests : Tests α V I I where
  leaving l := (J.cut l).side
  coming r := (J.cut r).side
  left i l u := J.use i l ∧ u=part (J.cut l).word (J.start i) (J.cut l).a
  right r := (J.cut r).right

variable {J}

theorem starts (entry : J.points w p i) : J.start i=p := by
  cases i with
  | inl _ => exact Eq.symm entry
  | inr _ => exact entry.2

theorem seen (place : (J.cut l).place R a) :
    J.tests.Seen (J.cut l).word (J.cut l).b (a.need g (J.cut l).word.length) l := by
  refine ⟨rfl,?_⟩
  intro v lo room hi
  exact ⟨v,lo,Nat.le_trans place.2.2 room,hi,rfl⟩

end Book
end
end GSH.Mixed.Trial
