import Bridge
import SharpCounts

/-!
# Joint optimality of the two counts in the OpenAI expression grammar

Only the syntax constructors displayed in Model.lean are counted.
The star bound does not impose any restriction on complements.
The complement lower bound assumes generalized height at most one.
-/
set_option autoImplicit false
open OAI.GeneralizedStarHeight
open Comparison
universe u
namespace Sharp
variable {A : Type u} {B : Type}

def stars : Expression A → ℕ
  | .zero | .one | .letter _ => 0
  | .union x y | .concat x y => stars x + stars y
  | .compl x => stars x
  | .star x => stars x + 1

def complements : Expression A → ℕ
  | .zero | .one | .letter _ => 0
  | .union x y | .concat x y => complements x + complements y
  | .compl x => complements x + 1
  | .star x => complements x

def complementHeight : Expression A → ℕ
  | .zero | .one | .letter _ => 0
  | .union x y | .concat x y => max (complementHeight x) (complementHeight y)
  | .compl x => complementHeight x + 1
  | .star x => complementHeight x

theorem encode_stars (k : B ≃ A) (e : GSH.Expr B) :
    stars (encode k e) = e.starCount := by
  induction e <;> simp_all only [encode,stars,GSH.Expr.starCount]

theorem encode_complements (k : B ≃ A) (e : GSH.Expr B) :
    complements (encode k e) = e.complementCount := by
  induction e <;> simp_all only [encode,complements,GSH.Expr.complementCount]

theorem encode_depth (k : B ≃ A) (e : GSH.Expr B) :
    complementHeight (encode k e) = e.complementHeight := by
  induction e <;> simp_all only [encode,complementHeight,GSH.Expr.complementHeight]

theorem two_each [Finite A] (L : Language A) (reg : L.IsRegular) :
    ∃ E : Expression A, E.language = L ∧ E.height = 1 ∧
      stars E = 2 ∧ complements E = 2 ∧ complementHeight E = 1 := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨v,h,h₁,h₂,h₃,h₄⟩ := GSH.two_stars (listed (Fin n)) _
    ((regular_iff e.symm L).mp reg)
  refine ⟨encode e.symm v,?_,?_⟩
  · apply Language.ext
    intro w
    obtain ⟨u,rfl⟩ := e.symm.surjective.list_map w
    exact Iff.of_eq (congrFun ((encode_language e.symm v).trans h) u)
  · rw [encode_height,encode_stars,encode_complements,encode_depth]
    exact ⟨h₁,h₂,h₃,h₄⟩

/-- The binary language of the manuscript, using false for a and true for b.
For the empty input both endpoint flags are false. -/
def witness : Language Bool := {w |
  (decide (w.count true % 2 = 1) ^^ (w.head?.getD false && w.getLast?.getD false)) = false}

private theorem witness_pull : pull (Equiv.refl Bool) witness = BinaryStar.target false := by
  apply GSH.ext
  intro w
  change BinaryStar.target false (w.map id) ↔ _
  rw [List.map_id]

theorem sharp :
    witness.IsRegular ∧ ¬ HasHeightAtMost witness 0 ∧
    (∃ E : Expression Bool, E.language = witness ∧ E.height = 1 ∧
      stars E = 2 ∧ complements E = 2 ∧ complementHeight E = 1) ∧
    ∀ E : Expression Bool, E.language = witness →
      2 ≤ stars E ∧ (E.height ≤ 1 → 2 ≤ complements E) := by
  let k := Equiv.refl Bool
  obtain ⟨reg,positive,_,low⟩ := SharpCounts.simultaneous false
  have hw : witness.IsRegular := by rwa [regular_iff k,witness_pull]
  refine ⟨hw,?_,two_each _ hw,fun E eq => ?_⟩
  · rwa [height_iff k,witness_pull]
  · have h : (decode k E).eval = BinaryStar.target false := by
      rw [← encode_language k,encode_decode,eq,witness_pull]
    have bounds := low _ h
    rwa [← encode_stars k,← encode_height k,← encode_complements k,encode_decode] at bounds

/-- Any universal pair of budgets, including over each higher universe by
renaming, is sufficient precisely when each budget is at least two.
Here Type is sufficient to test necessity using the binary alphabet. -/
theorem universal (s c : ℕ) :
    (∀ {X : Type} [Finite X], ∀ L : Language X, L.IsRegular →
       ∃ E : Expression X, E.language = L ∧ E.height ≤ 1 ∧
         stars E ≤ s ∧ complements E ≤ c ∧ complementHeight E ≤ 1) ↔
    2 ≤ s ∧ 2 ≤ c := by
  constructor
  · intro h
    obtain ⟨E,spec,ht,hs,hc,_⟩ := h witness sharp.1
    obtain ⟨lo,lo'⟩ := sharp.2.2.2 _ spec
    exact ⟨lo.trans hs,(lo' ht).trans hc⟩
  · rintro ⟨hs,hc⟩ X hX L reg
    obtain ⟨E,h,ht,a,b,d⟩ := two_each L reg
    exact ⟨E,h,by omega,by omega,by omega,by omega⟩

end Sharp

#check Sharp.two_each
#check Sharp.sharp
#check Sharp.universal
#print axioms Sharp.two_each
#print axioms Sharp.sharp
#print axioms Sharp.universal
