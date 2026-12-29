module

public import GSH.Founding.Finish
public import GSH.Mixed.HHComplete
public import GSH.Decision.Minimum
public import GSH.PositiveForm.Normal
public import GSH.Unary

@[expose] public section

/-!
# The generalized star height problem

The alphabet is unchanged throughout. Complement means complement in its
free monoid. See GSH.Language for the expression grammar and its semantics,
GSH.Observer for DFA semantics and GSH.Reduction for regularity.

The proof factors through a common finite dictionary. A pair of word
factorizations removes the additive term in the affine computation.
-/

set_option autoImplicit false
namespace GSH

theorem rejoin_law : Founding.RejoinLaw := by
  intro α M V Aux g R s code L b Θ n T p U D F J E₁ _ setup
  exact Mixed.Cold.Dossier.canRejoin setup

theorem uniform_construction : Whole.Universal :=
  Founding.RejoinLaw.universal rejoin_law

variable {A Q : Type}

/-- Every regular language over a finite alphabet has generalized star
height at most one. -/
theorem generalized_star_height (ha : Listed A) (L : Lang A) (regular : Regular L) :
    AtMost 1 L :=
  Whole.Universal.bound uniform_construction ha L regular

/-- An equivalent expression with no nested stars, in the original alphabet. -/
theorem height_one (ha : Listed A) (L : Lang A) (regular : Regular L) :
    ∃ e : Expr A, e.height ≤ 1 ∧ e.eval = L :=
  generalized_star_height ha L regular

/-- Even on one letter, a bound of zero fails. -/
theorem optimal_bound (n : Nat) :
    (∀ {A : Type}, Listed A → ∀ L : Lang A, Regular L → AtMost n L) ↔ 1≤n := by
  constructor
  · intro h
    cases n with
    | zero => exact ((sharp ()).2 (h (A:=Unit) ⟨[()],by simp⟩ _ regular_pairs)).elim
    | succ k => omega
  · exact fun p _ ha L reg => (generalized_star_height ha L reg).up p

/-- A common finite dictionary works for all the terms of a finite union
of pairwise intersections of positive expressions. -/
theorem normal_form (ha : Listed A) (L : Lang A) (regular : Regular L) :
    ∃ (D : List (Word A)) (P : List (PositiveForm.Pair A)), ∀ w,
      L w ↔ ∃ p ∈ P, PositiveForm.side D p.first w ∧ PositiveForm.side D p.second w :=
  normal_form_of_universal uniform_construction ha L regular

/-- Computable minimum on any presented DFA, including a nonminimal one. -/
theorem exact_height (C : Machine A Q) [DecidablePred C.accepts] [DecidableEq Q]
    {alphabet : List A} {states : List Q}
    (ha : ∀ a, a ∈ alphabet) (hq : ∀ q, q ∈ states) (n : Nat) :
    AtMost n C.lang ↔ Decision.height C alphabet states ≤ n :=
  Decision.minimum_of_bound C
    (generalized_star_height ⟨_,ha⟩ _ ⟨Q,C,⟨_,hq⟩,rfl⟩) ha hq n

theorem height_realized (C : Machine A Q) [DecidablePred C.accepts] [DecidableEq Q]
    {alphabet : List A} {states : List Q}
    (ha : ∀ a, a ∈ alphabet) (hq : ∀ q, q ∈ states) :
    (∃ e : Expr A, e.eval=C.lang ∧ e.height=Decision.height C alphabet states) ∧
    (∀ e : Expr A, e.eval=C.lang → Decision.height C alphabet states≤e.height) :=
  Decision.realizes_of_bound C
    (generalized_star_height ⟨_,ha⟩ _ ⟨Q,C,⟨_,hq⟩,rfl⟩) ha hq

end GSH
