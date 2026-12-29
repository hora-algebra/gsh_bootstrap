import GSH.Synthesis.Reach
import GSH.Synthesis.Table
import GSH.Synthesis.Compiler

/-!
Equivalence reduces to agreement at each reachable pair of states. In the
finite-alphabet compiler, trim after each product and subset construction.
-/

set_option autoImplicit false
namespace GSH.Synthesis

variable {A Q : Type} (letters : List A) (ha : ∀ a, a ∈ letters)

namespace DFA

def ofMachine (C : Machine A Q) [DecidableEq Q] [DecidablePred C.accepts]
    (states : List Q) (hq : ∀ q, q ∈ states) : DFA A where
  Q := Q
  eq := inferInstance
  enumerate _ := states
  complete := hq
  step := C.update
  start := C.start
  yes q := decide (C.accepts q)

theorem ofMachine_lang (C : Machine A Q) [DecidableEq Q] [DecidablePred C.accepts]
    (states : List Q) (hq : ∀ q, q ∈ states) :
    (ofMachine C states hq).lang = C.lang := by
  apply GSH.ext
  intro w
  change decide (C.accepts (C.run w)) = true ↔ C.accepts (C.run w)
  exact decide_eq_true_iff

variable (D E : DFA A)

def equivalent : Bool :=
  let P := D.pair E (· == ·)
  (P.reachable letters ha).val.all P.yes

theorem equivalent_iff :
    equivalent letters ha D E = true ↔ D.lang = E.lang := by
  let P := D.pair E (· == ·)
  have one (w : Word A) : P.yes (P.run w) = true ↔ (D.lang w ↔ E.lang w) := by
    change P.yes ((D.pair E (· == ·)).run w) = true ↔ _
    rw [run_pair]
    change (D.yes (D.run w) == E.yes (E.run w)) = true ↔
      (D.yes (D.run w) = true ↔ E.yes (E.run w) = true)
    simp
  change (P.reachable letters ha).val.all P.yes = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro all
    exact GSH.ext fun w => (one w).mp
      (all _ (((P.reachable letters ha).property _).mpr ⟨w, rfl⟩))
  · intro eq q h
    obtain ⟨w, rfl⟩ := ((P.reachable letters ha).property q).mp h
    exact (one w).mpr (by rw [eq])

end DFA

variable [DecidableEq A]

def compileOver : Expr A → DFA A
  | .empty => .empty
  | .eps => .eps
  | .atom a => .atom a
  | .sum e f => (((compileOver e).pair (compileOver f) (· || ·)).trim letters ha).indexed letters ha
  | .cat e f => (((compileOver e).cat (compileOver f)).trim letters ha).indexed letters ha
  | .compl e => (compileOver e).compl
  | .star e => ((compileOver e).star.trim letters ha).indexed letters ha

theorem compileOver_correct (e : Expr A) : (compileOver letters ha e).lang = e.eval := by
  induction e with
  | empty => exact DFA.empty_lang
  | eps => exact DFA.eps_lang
  | atom a => exact DFA.atom_lang _
  | sum e f ih jh => rw [compileOver, DFA.indexed_lang, DFA.trim_lang, DFA.union_lang, ih, jh]; rfl
  | cat e f ih jh => rw [compileOver, DFA.indexed_lang, DFA.trim_lang, DFA.cat_lang, ih, jh]; rfl
  | compl e ih => rw [compileOver, DFA.compl_lang, ih]; rfl
  | star e ih => rw [compileOver, DFA.indexed_lang, DFA.trim_lang, DFA.star_lang, ih]; rfl

end GSH.Synthesis
