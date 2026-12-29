import GSH.Synthesis.Search
import GSH.Synthesis.Equivalent

/-!
Find an expression at a prescribed attainable star height by testing
equivalence of reachable deterministic state pairs.
-/

set_option autoImplicit false
namespace GSH.Synthesis

variable {A : Type} [DecidableEq A] (letters : List A) (ha : ∀ a, a ∈ letters)
    (D : DFA A) (height : Nat)

def matchesAt (e : Expr A) : Bool :=
  decide (e.height = height) && DFA.equivalent letters ha (compileOver letters ha e) D

theorem matchesAt_iff (e : Expr A) :
    matchesAt letters ha D height e = true ↔ e.eval = D.lang ∧ e.height = height := by
  rw [matchesAt, Bool.and_eq_true, decide_eq_true_eq, DFA.equivalent_iff,
    compileOver_correct, and_comm]

def atHeight (attained : ∃ e : Expr A, e.eval = D.lang ∧ e.height = height) :
    {e : Expr A // e.eval = D.lang ∧ e.height = height ∧
      ∀ f : Expr A, f.eval = D.lang → f.height = height → operators e ≤ operators f} :=
  let answer := findLeast letters ha (matchesAt letters ha D height) (by
    obtain ⟨e, h⟩ := attained
    exact ⟨e, (matchesAt_iff letters ha D height e).mpr h⟩)
  ⟨answer.val, by
    have eq := (matchesAt_iff letters ha D height _).mp answer.property.1
    exact ⟨eq.1, eq.2, fun f correct low =>
      answer.property.2 f ((matchesAt_iff letters ha D height _).mpr ⟨correct, low⟩)⟩⟩

end GSH.Synthesis
