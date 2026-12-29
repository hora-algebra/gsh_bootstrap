-- SPDX-License-Identifier: Apache-2.0
-- The expression model below is adapted from OpenAI's openai/math repository.
-- See THIRD_PARTY.md for the exact source and the adaptation.
module

public import Mathlib.Computability.DFA

@[expose] public section

namespace OAI

namespace GeneralizedStarHeight

universe u

inductive Expression (Alphabet : Type u) : Type u
  | zero : Expression Alphabet
  | one : Expression Alphabet
  | letter : Alphabet → Expression Alphabet
  | union : Expression Alphabet → Expression Alphabet → Expression Alphabet
  | concat : Expression Alphabet → Expression Alphabet → Expression Alphabet
  | compl : Expression Alphabet → Expression Alphabet
  | star : Expression Alphabet → Expression Alphabet

namespace Expression

open scoped Computability

def language {Alphabet : Type u} : Expression Alphabet → Language Alphabet
  | .zero => 0
  | .one => 1
  | .letter a => {[a]}
  | .union P Q => P.language + Q.language
  | .concat P Q => P.language * Q.language
  | .compl P => P.languageᶜ
  | .star P => P.language∗

def height {Alphabet : Type u} : Expression Alphabet → ℕ
  | .zero | .one | .letter _ => 0
  | .union P Q | .concat P Q => max P.height Q.height
  | .compl P => P.height
  | .star P => 1 + P.height

end Expression

def HasHeightAtMost {Alphabet : Type u} (L : Language Alphabet) (n : ℕ) : Prop :=
  ∃ P : Expression Alphabet, P.language = L ∧ P.height ≤ n

end GeneralizedStarHeight

end OAI

/-! Principal theorems of Generalized Star Height at Most One (Hexagon 2612.10435v2). -/

set_option autoImplicit false

universe u

open OAI.GeneralizedStarHeight

namespace GSH.Registry

/-- Every regular language over a finite alphabet has generalized star height at most one. -/
theorem height_one {Alphabet : Type u} [Finite Alphabet]
    (L : Language Alphabet) (hL : L.IsRegular) : HasHeightAtMost L 1 := by
  sorry

/-- The upper bound is attained over the one-letter alphabet. -/
theorem height_one_optimal : ∃ L : Language Unit, L.IsRegular ∧
    HasHeightAtMost L 1 ∧ ¬ HasHeightAtMost L 0 := by
  sorry

end GSH.Registry
