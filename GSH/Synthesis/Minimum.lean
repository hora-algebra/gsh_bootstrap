import GSH.Solution
import GSH.Synthesis.Selector

/-!
# Effective optimal expression synthesis

The computed height comes from the DFA decision procedure. At that height
we enumerate expressions in order of increasing operator count. The proof
of `height_realized` guarantees termination, without supplying any of the
letters or expressions used by the search. Exhaustive enumeration makes this a
computability result. Large search spaces can be impractical.
-/

set_option autoImplicit false
namespace GSH.Synthesis

variable {A Q : Type}

/-- Height is the primary objective. Among expressions of that minimum
height, minimize the number of operation symbols. -/
structure Optimal (L : Lang A) (e : Expr A) : Prop where
  correct : e.eval = L
  low : e.height ≤ 1
  minimum : ∀ f : Expr A, f.eval = L → e.height ≤ f.height
  fewest : ∀ f : Expr A, f.eval = L → f.height = e.height → operators e ≤ operators f

variable [DecidableEq A]

/-- Synthesize a minimum-height expression for a presented DFA. The supplied
lists need to cover the alphabet and the states. Neither must be duplicate-free. -/
def synthesize (C : Machine A Q) [DecidablePred C.accepts] [DecidableEq Q]
    (alphabet : List A) (states : List Q) (ha : ∀ a, a ∈ alphabet) (hq : ∀ q, q ∈ states) :
    {e : Expr A // Optimal C.lang e ∧ e.height = Decision.height C alphabet states} :=
  let D := DFA.ofMachine C states hq
  have eq : D.lang = C.lang := DFA.ofMachine_lang _ _ _
  let best := height_realized C ha hq
  let answer := atHeight alphabet ha D (Decision.height C alphabet states)
    (by rw [eq]; exact best.1)
  ⟨answer.val, by
    have info := answer.property
    refine ⟨⟨info.1.trans eq, ?_, ?_, ?_⟩, info.2.1⟩
    · rw [info.2.1, Decision.height]
      split <;> omega
    · intro f same
      exact Nat.le_trans (Nat.le_of_eq info.2.1) (best.2 f same)
    · intro f same level
      exact info.2.2 f (same.trans eq.symm) (level.trans info.2.1)⟩

/-- Replace any generalized expression by an equivalent expression of
minimum star height on the same finite alphabet. -/
def normalize (alphabet : List A) (ha : ∀ a, a ∈ alphabet) (e : Expr A) :
    {f : Expr A // Optimal e.eval f} :=
  let D := compileOver alphabet ha e
  letI := D.eq
  letI : DecidablePred D.machine.accepts := fun q =>
    inferInstanceAs (Decidable (D.yes q = true))
  let result := synthesize D.machine alphabet D.states ha D.full
  ⟨result.val, by
    have eq : D.machine.lang = e.eval := compileOver_correct alphabet ha e
    rw [← eq]
    exact result.property.1⟩

end GSH.Synthesis
