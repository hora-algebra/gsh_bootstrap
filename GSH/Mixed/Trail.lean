module

public import GSH.Mixed.Flux

@[expose] public section

/-!
Unbounded forward paths are regular even if two letter marks
may correspond to different positions at one structural gap.
For the last step, all the trailing zero moves may be included.
For the empty path no zero movement is charged.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M D : Type} {d : Nat}
  {t x y z : Tape α M D d} {i j k m : Nat}
  {p : Tape α M D d → Nat → Nat → Prop}


inductive Trail (p : Tape α M D d → Nat → Nat → Prop) (t : Tape α M D d) :
    Nat → Nat → Prop
  | refl (i : Nat) : Trail p t i i
  | step {i m j : Nat} (lt : i<m) (edge : p t i m) (tail : Trail p t m j) : Trail p t i j

namespace Trail

theorem le (h : Trail p t i j) : i≤j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ _ ih => omega

theorem join (h : Trail p t i j) (g : Trail p t j k) : Trail p t i k := by
  induction h with
  | refl => exact g
  | step l e _ ih => exact .step l e (ih g)

theorem single (l : i<j) (e : p t i j) : Trail p t i j := .step l e (.refl _)

def test (p : Tape α M D d → Nat → Nat → Prop) (x y z : Tape α M D d) :=
  headAt x<headAt (x++y) ∧ p (x++y++z) (headAt x) (headAt (x++y))

theorem sound (h : Flux (test p) x y z) :
    Trail p (x++y++z) (headAt x) (headAt (x++y)) := by
  induction h with
  | nil => rw [List.append_nil];exact .refl _
  | @add x u v z active yes tail ih =>
    rw [←List.append_assoc x u v]
    exact .step yes.1 (by rw [List.append_assoc (x++u) v z];exact yes.2) ih

theorem complete (h : Trail p t i j)
    (word : t=x++y++z) (lo : headAt x=i) (hi : headAt (x++y)=j) (lt : i<j) :
    Flux (test p) x y z := by
  induction h generalizing x y with
  | refl => omega
  | @step i m j l e h ih =>
    have le := h.le
    by_cases stop : m=j
    · subst m t
      rw [←List.append_nil y]
      exact .add (by intro k;rw [k,List.append_nil] at hi;omega) ⟨by omega,
        by rw [List.nil_append,lo,hi];exact e⟩ (.nil _ _)
    rw [head_advance] at hi
    obtain ⟨u,v,rfl,b⟩ := split_letters y (m-i) (by omega)
    have x' : headAt (x++u)=m := by rw [head_advance];omega
    have u' : u≠[] := by intro r;rw [r,List.append_nil] at x';omega
    rw [←List.append_assoc x u v] at word
    refine .add u' ⟨by omega,?_⟩ (ih word x' ?_ (by omega))
    · rw [←List.append_assoc (x++u),←word,lo,x']
      exact e
    rw [←head_advance] at hi
    rw [List.append_assoc]
    exact hi

theorem criterion : Trail p (x++y++z) (headAt x) (headAt (x++y)) ↔
    headAt x=headAt (x++y) ∨ Flux (test p) x y z := by
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le h.le with a|b
    · exact .inl a
    exact .inr (h.complete rfl rfl rfl b)
  · rintro (e|h)
    · rw [e];exact .refl _
    exact sound h

end Trail

theorem Arc.walk (h : Arc p) : Arc (Trail p) := by
  have edge : Tri (Trail.test p) := (Arc.positive.two h And).marks
  exact ((Arc.delta 0).marks.two edge.flux Or).congr (fun _ _ _ => propext Trail.criterion.symm)

end
end GSH.Mixed.Cold
