module

public import GSH.CountClock.Arms

@[expose] public section

/-!
Matching the two unilateral witnesses over every genuine
common name. The integer core, the neutral digit and the
comparison digits all give their exact ordinary sums.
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


structure Pair (M : Machine p D U c) (l w : M.Arm) : Prop where
  left : M.Left l
  right : M.Right w
  same : l.tag=w.tag

theorem Left.rules (u : M.Left l) : l.face.leftOK (M.mode l.tag) := by
  rcases M.cases' l.tag with ⟨d,e,h⟩|⟨h,k⟩
  · rw [u.toClean.ordinary ⟨d,e,h⟩]
    exact (u.direct d e h).ok
  · exact (u.high h k).ok

theorem Right.rules (u : M.Right w) : w.face.rightOK M.s (M.mode w.tag) := by
  rcases M.cases' w.tag with ⟨d,e,h⟩|⟨h,k⟩
  · rw [u.toClean.ordinary ⟨d,e,h⟩]
    exact (u.direct d e h).ok
  · exact (u.high h k).ok

namespace Pair
variable (r : M.Pair l w)
include r

theorem piece : M.layout.Left w.tag l.piece ∧ M.layout.Right w.tag w.piece := by
  refine ⟨?_,r.right.core⟩
  rw [←r.same];exact r.left.core

theorem low : M.window.Left w.tag (M.ticket w.tag) (M.claim w.tag) (M.mode w.tag) l.digits := by
  rw [←r.same];exact r.left.localize

theorem head : l.face.u=Core.lower M.s (M.plain w.tag) (M.ξ w.tag)
    (M.layout.encode l.piece) (M.floor w.tag) := by
  rw [r.left.amount,Machine.head,r.same]

theorem sum :
    l.face.u+w.face.u=(M.data w.tag).n₀+
      M.s.W*(M.layout.encode l.piece+M.layout.encode w.piece)+M.s.C*(M.floor w.tag+w.nudge) := by
  have h : M.η w.tag=(M.data w.tag).n₀-M.ξ w.tag := rfl
  rw [r.head,r.right.amount,tail,Core.lower,Core.upper,h,Int.mul_add,Int.mul_add]
  have t := lift_sum (M.plain w.tag) M.s.W (M.ξ w.tag) ((M.data w.tag).n₀-M.ξ w.tag)
  omega

theorem legal : Face.Match M.s (M.mode w.tag) l.face w.face := by
  have t := r.left.rules
  rw [r.same] at t
  refine ⟨r.left.bound,r.right.bound,?_,?_,t,r.right.rules⟩
  · obtain ⟨l₀,h₀⟩ := (M.data w.tag).positive
    change (M.data w.tag).n₀<M.s.W at h₀
    obtain ⟨l₁,h₁⟩ := (M.layout.pair r.piece.1 r.piece.2).1
    obtain ⟨l₂,h₂⟩ := r.right.neutral
    have a := Int.le_of_lt M.s.wp
    have b := Int.le_of_lt M.s.cp
    have e := Int.mul_nonneg a l₁
    have e' := Int.mul_le_mul_of_nonneg_left (show _+1≤_ from h₁) a
    rw [Int.mul_add,Int.mul_one,show M.s.W*M.layout.sizes.order=M.s.C from M.fits] at e'
    have f := Int.mul_nonneg b l₂
    have f' := Int.mul_le_mul_of_nonneg_left (show _+1≤_ from h₂) b
    rw [Int.mul_add,Int.mul_one,Int.mul_comm _ 1000] at f'
    rw [r.sum,M.s.gate.middle]
    unfold Digit
    omega
  · rw [←r.left.comp,←r.right.comp]
    exact M.window.bound r.low.1 r.right.localize.1
end Pair
end Machine
end
end GSH.CountClock

