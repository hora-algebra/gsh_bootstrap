import Bridge
import GSH.Synthesis.Minimum

/-!
# Computing the exact minimum using the Mathlib DFA and the OpenAI syntax

The inputs include exhaustive lists, not an ordering of the types.
No classical decision procedure is required. We write the main equivalence
for arbitrary natural numbers, not only 0 and 1.
-/
set_option autoImplicit false
open OAI.GeneralizedStarHeight
open Comparison

namespace ExactHeight
variable {A Q : Type}

/-- The machine on the same alphabet. -/
abbrev core (M : DFA A Q) := machine (Equiv.refl A) M

/-- Cost of a term of the original syntax, independently of its alphabet. -/
def operators {Alpha : Type*} : Expression Alpha → ℕ
  | .zero | .one | .letter _ => 0
  | .union x y | .concat x y => operators x + operators y + 1
  | .compl x | .star x => operators x + 1

private theorem operators_encode (e : GSH.Expr A) :
    operators (encode (Equiv.refl A) e) = GSH.Synthesis.operators e := by
  induction e <;> simp_all only [encode,operators,GSH.Synthesis.operators]

private theorem same {L R : Language A}
    (h : pull (Equiv.refl A) L = pull (Equiv.refl A) R) : L=R := by
  apply Language.ext
  intro w
  have g : w.map id ∈ L ↔ w.map id ∈ R := Iff.of_eq (congrFun h w)
  rwa [List.map_id] at g

section
variable (M : DFA A Q) [accept : DecidablePred (fun q => q ∈ M.accept)] [DecidableEq Q]

/-- Computable minimum, using a Boolean test on the transition monoid. -/
def minimum (letters : List A) (states : List Q) : ℕ :=
  @GSH.Decision.height A Q (core M) accept _ letters states

/-- In particular the zero test is exact for nonminimal automata as well. -/
theorem decide_minimum {letters : List A} {states : List Q}
    (ha : ∀ a, a ∈ letters) (hq : ∀ q, q ∈ states) (n : ℕ) :
    HasHeightAtMost M.accepts n ↔ minimum M letters states ≤ n := by
  rw [height_iff (Equiv.refl A),machine_lang]
  exact @GSH.exact_height A Q (core M) accept _ letters states ha hq n

/-- An executable witness with a proof of minimum height and, at that
height, the fewest operation nodes. Enumerating terms can be expensive. -/
def expression [DecidableEq A] (letters : List A) (states : List Q)
    (ha : ∀ a, a ∈ letters) (hq : ∀ q, q ∈ states) :
    {E : Expression A //
      E.language = M.accepts ∧ E.height = minimum M letters states ∧ E.height ≤ 1 ∧
      ∀ R : Expression A, R.language = M.accepts →
        E.height ≤ R.height ∧ (R.height = E.height → operators E ≤ operators R)} := by
  let k := Equiv.refl A
  letI : DecidablePred (core M).accepts := accept
  let best := GSH.Synthesis.synthesize (core M) letters states ha hq
  have h := best.property.1
  refine ⟨encode k best.val,?_,?_,?_,?_⟩
  · apply same
    rw [machine_lang,encode_language]
    exact h.correct
  · rw [encode_height]
    exact best.property.2
  · rw [encode_height]
    exact h.low
  · intro R hR
    have hr : (decode k R).eval = (core M).lang := by
      rw [← encode_language k,encode_decode,hR,machine_lang]
    have ht : (decode k R).height = R.height := by
      rw [← encode_height k,encode_decode]
    have ho : GSH.Synthesis.operators (decode k R) = operators R := by
      rw [← operators_encode,encode_decode]
    rw [encode_height,operators_encode,← ht,← ho]
    exact ⟨h.minimum _ hr,h.fewest _ hr⟩

end
end ExactHeight

#check ExactHeight.minimum
#check ExactHeight.decide_minimum
#check ExactHeight.expression
#print axioms ExactHeight.decide_minimum
#print axioms ExactHeight.expression
