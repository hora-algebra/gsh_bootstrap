module

public import GSH.Mixed.Core.Opportunity

@[expose] public section

/-! A reduction of sparse sets to the numerical selection theorem.
The abstract book used for counting need not contain the physical
proposals. A single auxiliary issue per short component is sufficient,
as long as that issue is at the actual marked arrival if there is one. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
open GSH.Control
noncomputable section

variable {x y i j k t e : Nat} {A : Recall.Line}
  {s : Scales} {bad mark : Nat → Prop}

structure Thinning (s : Scales) (bad mark : Nat → Prop) : Prop where
  start : ∀ x, bad x → s.K≤x
  narrow : ∀ x y, bad x → bad y → x≤y+5*s.K → y≤x+5*s.K → x≤y+s.c
  gaps : ∀ x y, mark x → mark y → x<y → x+5*s.K<y
  records : ∀ x, mark x → bad x

namespace Thinning

def ball (s : Scales) (f : Nat → Prop) (x y : Nat) :=
  f y ∧ x≤y+3*s.K ∧ y≤x+3*s.K

def select (s : Scales) (bad mark : Nat → Prop) (x : Nat) :=
  if h : ∃ y, ball s mark x y then h.choose
  else if g : ∃ y, ball s bad x y then g.choose else 0

variable (g : Thinning s bad mark)
include g

theorem marked (m : mark x) : select s bad mark x=x := by
  have a : ∃ y, ball s mark x y := ⟨x,m,by omega,by omega⟩
  rw [select,dite_eq_left a]
  obtain ⟨p,l,r⟩ := a.choose_spec
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun z => by have := g.gaps _ _ m p z;omega))
    (Nat.le_of_not_gt (fun z => by have := g.gaps _ _ p m z;omega))

theorem centered (b : bad x) : bad (select s bad mark x) ∧
    x≤select s bad mark x+s.c ∧ select s bad mark x≤x+s.c := by
  have h : ball s bad x (select s bad mark x) := by
    unfold select
    split
    · next k =>
      obtain ⟨m,l,r⟩ := k.choose_spec
      exact ⟨g.records _ m,l,r⟩
    have k : ∃ y, ball s bad x y := ⟨x,b,by omega,by omega⟩
    rw [dite_eq_left k]
    exact k.choose_spec
  obtain ⟨z,l,r⟩ := h
  exact ⟨z,g.narrow _ _ b z (by omega) (by omega),
    g.narrow _ _ z b (by omega) (by omega)⟩

theorem same_ball {f : Nat → Prop} (b : bad x)
    (l : x≤y+2*s.K) (r : y≤x+2*s.K) (small : ∀ z, f z → bad z) :
    ball s f x=ball s f y := by
  funext z
  have := s.slack
  apply propext

  constructor <;> rintro ⟨k,u,v⟩ <;>
    have m := small _ k <;>
    have a := g.narrow _ _ b m (by omega) (by omega) <;>
    have c := g.narrow _ _ m b (by omega) (by omega) <;>
    exact ⟨k,by omega,by omega⟩

theorem near (b : bad x) (l : x≤y+2*s.K) (r : y≤x+2*s.K) :
    select s bad mark x=select s bad mark y := by
  unfold select
  rw [g.same_ball b l r g.records,g.same_ball b l r (f:=bad) (fun _ a => a)]

end Thinning
end
end GSH.Mixed.Cold

