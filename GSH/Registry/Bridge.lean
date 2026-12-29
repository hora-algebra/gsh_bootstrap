module

public import GSH.Registry.Model
public import GSH.Unary

@[expose] public section

/-!
# Comparison with the Mathlib and OpenAI formulations

For any bijection between a small alphabet and an arbitrary alphabet,
prove both directions of the regularity and height equivalences.
The two definitions of the Kleene star are compared explicitly.
This file does not import the solution of the upper bound.
-/

set_option autoImplicit false
open scoped Computability
open OAI.GeneralizedStarHeight
universe u

namespace GSH.Registry.Comparison
variable {A : Type u} {B : Type} (k : B ≃ A)

/-- Pull a language back along a renaming of letters. -/
def pull (L : Language A) : GSH.Lang B := fun w => w.map k ∈ L

private theorem back {X : Type*} {Y : Type*} (f : X ≃ Y) (w : List X) :
    (w.map f).map f.symm = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, Equiv.symm_apply_apply, ih]

private theorem forth (v : List A) : (v.map k.symm).map k = v :=
  back k.symm v

private theorem pull_injective {L R : Language A} (h : pull k L = pull k R) : L = R := by
  apply Language.ext
  intro v
  have eq : (v.map k.symm).map k ∈ L ↔ (v.map k.symm).map k ∈ R :=
    Iff.of_eq (congrFun h _)
  rwa [forth] at eq

private theorem pull_mul (L R : Language A) :
    pull k (L * R) = GSH.join (pull k L) (pull k R) := by
  apply GSH.ext
  intro w
  change w.map k ∈ L * R ↔ _
  rw [Language.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, eq⟩
    refine ⟨a.map k.symm, b.map k.symm, ?_, ?_, ?_⟩
    · unfold pull
      rwa [forth]
    · unfold pull
      rwa [forth]
    · rw [← List.map_append, eq, back]
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a.map k, ha, b.map k, hb, (List.map_append ..).symm⟩

/-- Arbitrary finite factorizations in Mathlib agree with inductive iteration.
No nonemptiness restriction is imposed on the alphabet or on the factors. -/
theorem pull_star (L : Language A) : pull k (L∗) = GSH.Iter (pull k L) := by
  apply GSH.ext
  intro w
  change w.map k ∈ L∗ ↔ _
  constructor
  · rintro ⟨chunks, eq, good⟩
    have fromList (xs : List (List A)) (h : ∀ v ∈ xs, v ∈ L) :
        GSH.Iter (pull k L) (xs.flatten.map k.symm) := by
      induction xs with
      | nil => exact .nil
      | cons v vs ih =>
        rw [List.flatten_cons, List.map_append]
        apply GSH.Iter.cons
        · unfold pull
          rw [forth]
          exact h _ List.mem_cons_self
        · exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have iter := fromList chunks good
    rwa [← eq, back] at iter
  · intro iter
    induction iter with
    | nil => exact Language.nil_mem_kstar L
    | @cons p v head _ ih =>
      obtain ⟨xs, eq, good⟩ := Language.mem_kstar.mp ih
      refine Language.mem_kstar.mpr ⟨p.map k :: xs, ?_, ?_⟩
      · rw [List.map_append, List.flatten_cons, eq]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact head
        · exact good _ hx

def encode : GSH.Expr B → Expression A
  | .empty => .zero
  | .eps => .one
  | .atom a => .letter (k a)
  | .sum e f => .union (encode e) (encode f)
  | .cat e f => .concat (encode e) (encode f)
  | .compl e => .compl (encode e)
  | .star e => .star (encode e)

def decode : Expression A → GSH.Expr B
  | .zero => .empty
  | .one => .eps
  | .letter a => .atom (k.symm a)
  | .union e f => .sum (decode e) (decode f)
  | .concat e f => .cat (decode e) (decode f)
  | .compl e => .compl (decode e)
  | .star e => .star (decode e)

theorem encode_decode (E : Expression A) : encode k (decode k E) = E := by
  induction E <;> simp_all only [encode, decode, Equiv.apply_symm_apply]

theorem encode_height (e : GSH.Expr B) : (encode k e).height = e.height := by
  induction e <;> simp_all only [encode, Expression.height, GSH.Expr.height, Nat.add_comm]

theorem encode_language (e : GSH.Expr B) :
    pull k (encode k e).language = e.eval := by
  induction e with
  | empty => rfl
  | eps =>
    apply GSH.ext
    intro w
    change w.map k = [] ↔ w = []
    exact List.map_eq_nil_iff
  | atom a =>
    apply GSH.ext
    intro w
    change w.map k = [k a] ↔ w = [a]
    constructor
    · intro h
      have eq := congrArg (List.map k.symm) h
      rwa [back, List.map_cons, List.map_nil, Equiv.symm_apply_apply] at eq
    · rintro rfl
      rfl
  | sum e f he hf =>
    rw [GSH.Expr.eval, ← he, ← hf]
    rfl
  | cat e f he hf =>
    rw [encode, Expression.language, pull_mul, he, hf, GSH.Expr.eval]
  | compl e he =>
    rw [GSH.Expr.eval, ← he]
    rfl
  | star e he =>
    rw [encode, Expression.language, pull_star, he, GSH.Expr.eval]

theorem height_iff (L : Language A) (n : ℕ) :
    HasHeightAtMost L n ↔ GSH.AtMost n (pull k L) := by
  constructor
  · rintro ⟨E, rfl, h⟩
    refine ⟨decode k E, ?_, ?_⟩
    · rwa [← encode_height k, encode_decode]
    · rw [← encode_language k, encode_decode]
  · rintro ⟨e, h, he⟩
    refine ⟨encode k e, pull_injective k ?_, ?_⟩
    · rw [encode_language, he]
    · rwa [encode_height]

theorem listed (X : Type) [Fintype X] : GSH.Listed X :=
  ⟨Finset.univ.toList, by simp⟩

def machine {Q : Type} (M : DFA A Q) : GSH.Machine B Q where
  update q b := M.step q (k b)
  start := M.start
  accepts q := q ∈ M.accept

theorem machine_lang {Q : Type} (M : DFA A Q) :
    pull k M.accepts = (machine k M).lang := by
  apply GSH.ext
  intro w
  change (w.map k).foldl M.step M.start ∈ M.accept ↔ _
  rw [List.foldl_map]
  rfl

theorem regular_iff (L : Language A) : L.IsRegular ↔ GSH.Regular (pull k L) := by
  classical
  constructor
  · rintro ⟨Q, inst, M, rfl⟩
    exact ⟨Q, machine k M, listed Q, machine_lang k M⟩
  · rintro ⟨Q, C, ⟨states, hq⟩, h⟩
    let M : DFA A Q := ⟨fun q a => C.update q (k.symm a), C.start, {q | C.accepts q}⟩
    refine ⟨Q, Fintype.ofList states hq, M, pull_injective k ?_⟩
    rw [machine_lang, h]
    have step : (fun (q : Q) b => C.update q (k.symm (k b))) = C.update := by
      funext q b
      simp only [Equiv.symm_apply_apply]
    apply GSH.ext
    intro w
    change C.accepts (w.foldl (fun q b => C.update q (k.symm (k b))) C.start) ↔ _
    rw [step]
    rfl

theorem unary_sharp : ∃ L : Language Unit, L.IsRegular ∧
    HasHeightAtMost L 1 ∧ ¬ HasHeightAtMost L 0 := by
  let L : Language Unit := {w | GSH.pairs () w}
  let f := Equiv.refl Unit
  have eq : pull f L = GSH.pairs () := by
    apply GSH.ext
    intro w
    change GSH.pairs () (w.map id) ↔ _
    rw [List.map_id]
  refine ⟨L, ?_⟩
  rw [regular_iff f, height_iff f, height_iff f, eq]
  exact ⟨GSH.regular_pairs, GSH.sharp ()⟩

end GSH.Registry.Comparison
