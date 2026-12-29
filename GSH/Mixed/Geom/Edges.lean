module

public import GSH.Mixed.Geom.Gather

@[expose] public section

/-!
All internal ages in a grouped pad sequence are tiny. Outer
bounds need to be checked just once on each side. Only the
leftmost group can possibly need a low-status test to bound
its output at an internal junction.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

namespace Group
variable {B Q : Group α} {l : List (Group α)}

def terminal : Group α → List (Group α) → Group α
  | B, [] => B
  | _, Q::l => terminal Q l

theorem terminal_last (R : Raw α g) (B : Group α) (l : List (Group α)) :
    (terminal B l).last R=endAt R B l := by
  induction l generalizing B with
  | nil => rfl
  | cons Q l ih => exact ih Q

namespace Meets
variable (h : Meets K w B Q)
include h

theorem ages : B.y<2*g.d ∧ Q.x<2*g.d := by
  have := h.tiny
  have := Nat.le_mul_of_pos_right B.y h.left.1.positive
  have := Nat.le_mul_of_pos_right Q.x h.right.1.positive
  omega

end Meets

namespace Good
variable (h : B.Good K w)
include h

theorem passive (tiny : B.x+B.y<90*g.base) :
    K.kind (B.run.count R)=.passive := by
  have := K.scales
  have e := (h.quotient (by omega)).2
  apply Classical.byContradiction
  intro nonempty
  have := K.onset _ nonempty
  omega

theorem internal (left : B.x<2*g.base) (right : B.y<2*g.d) : B.Free K := by
  have := K.scales
  have := g.positive
  rw [Free,h.passive (by omega)]
  rfl

end Good

namespace Sequence
variable (h : Sequence K w B l)
include h

theorem end_good : (terminal B l).Good K w ∧ 0<(terminal B l).z := by
  induction h with
  | final good pos => exact ⟨good,pos⟩
  | cons _ _ _ ih => exact ih

theorem edges (left : B.x<2*g.base) (right : (terminal B l).y<1502*g.base) :
    Chain K w B l := by
  have := K.scales
  have := g.positive
  induction h with
  | final good _ =>
    rw [terminal] at right
    exact .final good (by unfold Small;omega)
  | @cons B Q l m pos rest ih =>
    have := m.ages
    exact .cons m (by unfold Small;omega) (m.left.internal left m.ages.1)
      (m.right.many rest.positive) (ih (by omega) right)

theorem bounds (left : B.x<2*g.base) (right : (terminal B l).y<1502*g.base)
    (entry : Q∈B::l) : Q.Good K w ∧ 0<Q.z ∧ Q.Small g := by
  have := K.scales
  have := g.positive
  induction h with
  | @final B good pos =>
    rw [terminal] at right
    have e : Q=B := by simpa using entry
    subst Q
    exact ⟨good,pos,by unfold Small;omega⟩
  | @cons B X l m pos rest ih =>
    have := m.ages
    rcases List.mem_cons.mp entry with rfl|tail
    · exact ⟨m.left,pos,by unfold Small;omega⟩
    · exact ih (by omega) right tail

end Sequence
end Group
end
end GSH.Mixed.Geom
