import GSH.Language

/-!
Each side of the normal form has finite direct, initial, and final languages.
Its only star applies to the common finite dictionary.
-/

set_option autoImplicit false

namespace GSH

variable {A : Type}

def Expr.ComplementFree : Expr A → Prop
  | .empty | .eps | .atom _ => True
  | .sum e f | .cat e f => e.ComplementFree ∧ f.ComplementFree
  | .compl _ => False
  | .star e => e.ComplementFree

namespace PositiveForm

structure Side (A : Type) where
  direct : List (Word A)
  initial : List (Word A)
  final : List (Word A)

structure Pair (A : Type) where
  first : Side A
  second : Side A

def side (D : List (Word A)) (s : Side A) : Lang A :=
  either (fun w => w ∈ s.direct)
    (join (fun w => w ∈ s.initial)
      (join (Iter (fun w => w ∈ D)) (fun w => w ∈ s.final)))

private def wordExpr : Word A → Expr A
  | [] => .eps
  | a :: u => .cat (.atom a) (wordExpr u)

private theorem wordExpr_spec (u : Word A) :
    (wordExpr u).ComplementFree ∧ (wordExpr u).height = 0 ∧
      ∀ w, (wordExpr u).eval w ↔ w = u := by
  induction u with
  | nil => exact ⟨True.intro, rfl, fun _ => Iff.rfl⟩
  | cons a u ih =>
    obtain ⟨positive, height, eval⟩ := ih
    simp [wordExpr, Expr.ComplementFree, Expr.height, Expr.eval, join, positive, height, eval]

private def finiteExpr : List (Word A) → Expr A
  | [] => .empty
  | u :: S => .sum (wordExpr u) (finiteExpr S)

private theorem finiteExpr_spec (S : List (Word A)) :
    (finiteExpr S).ComplementFree ∧ (finiteExpr S).height = 0 ∧
      ∀ w, (finiteExpr S).eval w ↔ w ∈ S := by
  induction S with
  | nil => simp [finiteExpr, Expr.ComplementFree, Expr.height, Expr.eval]
  | cons u S ih =>
    obtain ⟨positive, height, eval⟩ := wordExpr_spec u
    obtain ⟨positiveRest, heightRest, evalRest⟩ := ih
    simp [finiteExpr, Expr.ComplementFree, Expr.height, Expr.eval, either,
      positive, height, eval, positiveRest, heightRest, evalRest]

def sideExpr (D : List (Word A)) (s : Side A) : Expr A :=
  .sum (finiteExpr s.direct)
    (.cat (finiteExpr s.initial) (.cat (.star (finiteExpr D)) (finiteExpr s.final)))

theorem sideExpr_spec (D : List (Word A)) (s : Side A) :
    (sideExpr D s).ComplementFree ∧ (sideExpr D s).height ≤ 1 ∧
      (sideExpr D s).eval = side D s := by
  have eval (S : List (Word A)) : (finiteExpr S).eval = (fun w => w ∈ S) :=
    GSH.ext (finiteExpr_spec S).2.2
  simp [sideExpr, side, Expr.ComplementFree, Expr.height, Expr.eval,
    (finiteExpr_spec _).1, (finiteExpr_spec _).2.1, eval]

end PositiveForm
end GSH
