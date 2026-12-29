module

public import Std

@[expose] public section

/-!
An explicit grammar for expressions with complement over a fixed alphabet.
Both union and concatenation are binary. Stars iterate finite lists of factors.
-/

set_option autoImplicit false
namespace GSH

abbrev Word (α : Type) := List α
abbrev Lang (α : Type) := Word α → Prop

variable {α β : Type}

def join (L R : Lang α) : Lang α := fun w =>
  ∃ u v, L u ∧ R v ∧ w = u ++ v

def either (L R : Lang α) : Lang α := fun w => L w ∨ R w

def both (L R : Lang α) : Lang α := fun w => L w ∧ R w

def neg (L : Lang α) : Lang α := fun w => ¬ L w

inductive Iter (L : Lang α) : Lang α
  | nil : Iter L []
  | cons {p w} (head : L p) (tail : Iter L w) : Iter L (p ++ w)

theorem Iter.append {L : Lang α} {p q : Word α}
    (hp : Iter L p) (hq : Iter L q) : Iter L (p ++ q) := by
  induction hp with
  | nil => exact hq
  | cons h _ ih => rw [List.append_assoc]; exact .cons h ih

theorem Iter.mono {L R : Lang α} (h : ∀ w, L w → R w)
    {w : Word α} (ha : Iter L w) : Iter R w := by
  induction ha with
  | nil => exact .nil
  | cons hl _ ih => exact .cons (h _ hl) ih

inductive Expr (α : Type)
  | empty
  | eps
  | atom (letter : α)
  | sum (E F : Expr α)
  | cat (E F : Expr α)
  | compl (E : Expr α)
  | star (E : Expr α)

def Expr.eval : Expr α → Lang α
  | .empty => fun _ => False
  | .eps => fun w => w = []
  | .atom a => fun w => w = [a]
  | .sum e f => either e.eval f.eval
  | .cat e f => join e.eval f.eval
  | .compl e => neg e.eval
  | .star e => Iter e.eval

def Expr.height : Expr α → Nat
  | .empty | .eps | .atom _ => 0
  | .sum e f | .cat e f => max e.height f.height
  | .compl e => e.height
  | .star e => e.height + 1

def AtMost (n : Nat) (L : Lang α) : Prop :=
  ∃ E : Expr α, E.height ≤ n ∧ E.eval = L

theorem ext {L R : Lang α} (h : ∀ w, L w ↔ R w) : L = R :=
  funext fun w => propext (h w)

namespace AtMost

variable {n k : Nat} {L R : Lang α}

theorem empty : AtMost n (fun _ : Word α => False) :=
  ⟨.empty, Nat.zero_le _, rfl⟩

theorem up (h : AtMost n L) (hn : n ≤ k) : AtMost k L := by
  obtain ⟨e, he, he'⟩ := h
  exact ⟨e, Nat.le_trans he hn, he'⟩

theorem sum (h : AtMost n L) (g : AtMost n R) : AtMost n (either L R) := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := g
  exact ⟨.sum e f, (show max e.height f.height ≤ n by omega), rfl⟩

theorem cat (h : AtMost n L) (g : AtMost n R) : AtMost n (join L R) := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := g
  exact ⟨.cat e f, (show max e.height f.height ≤ n by omega), rfl⟩

theorem compl (h : AtMost n L) : AtMost n (neg L) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨.compl e, he, rfl⟩

theorem inter (h : AtMost n L) (g : AtMost n R) : AtMost n (both L R) := by
  have eq : both L R = neg (either (neg L) (neg R)) := by
    apply GSH.ext
    simp [both, neg, either]
  rw [eq]
  exact (h.compl.sum g.compl).compl

theorem star (h : AtMost n L) : AtMost (n+1) (Iter L) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨.star e, Nat.succ_le_succ he, rfl⟩

theorem singleton (u : Word α) : AtMost 0 (fun w => w = u) := by
  induction u with
  | nil => exact ⟨.eps, Nat.le_refl _, rfl⟩
  | cons a u ih =>
    have hat : AtMost 0 (fun w => w = [a]) := ⟨.atom a, Nat.le_refl _, rfl⟩
    have eq : (fun w => w = a :: u) =
        join (fun w => w = [a]) (fun w => w = u) := by
      apply GSH.ext
      simp [join]
    rw [eq]
    exact hat.cat ih

theorem unionList (l : List β) (f : β → Lang α)
    (h : ∀ t, AtMost n (f t)) : AtMost n (fun w => ∃ t ∈ l, f t w) := by
  induction l with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false]
    exact empty
  | cons a l ih =>
    have eq : (fun w => ∃ t ∈ a :: l, f t w) =
        either (f a) (fun w => ∃ t ∈ l, f t w) := by
      apply GSH.ext
      simp [either, or_and_right, exists_or]
    rw [eq]
    exact (h a).sum ih

end AtMost

/-- A finite carrier. The list need not have distinct entries. -/
def Listed (β : Type) : Prop := ∃ b : List β, ∀ z, z ∈ b

theorem AtMost.union {n : Nat} (enum : Listed β) (f : β → Lang α)
    (h : ∀ t, AtMost n (f t)) : AtMost n (fun w => ∃ t, f t w) := by
  obtain ⟨l, hl⟩ := enum
  have eq : (fun w => ∃ t, f t w) = (fun w => ∃ t ∈ l, f t w) := by
    apply GSH.ext
    simp [hl]
  rw [eq]
  exact AtMost.unionList l f h

def boundedWords (l : List α) : Nat → List (Word α)
  | 0 => [[]]
  | n+1 => [] :: l.flatMap (fun a => (boundedWords l n).map (List.cons a))

theorem mem_boundedWords {l : List α} (h : ∀ a, a ∈ l)
    {u : Word α} {n : Nat} (k : u.length ≤ n) : u ∈ boundedWords l n := by
  induction n generalizing u with
  | zero => simp [boundedWords, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero k)]
  | succ n ih =>
    cases u with
    | nil => simp [boundedWords]
    | cons a u =>
      have t : u.length ≤ n := Nat.le_of_succ_le_succ k
      exact .tail _ (List.mem_flatMap.mpr ⟨a, h _, List.mem_map.mpr ⟨u, ih t, rfl⟩⟩)

theorem bounded_expr (enum : Listed α) (L : Lang α) (n : Nat)
    (h : ∀ w, L w → w.length ≤ n) : AtMost 0 L := by
  classical
  obtain ⟨l, hl⟩ := enum
  let words := (boundedWords l n).filter (fun w => decide (L w))
  have eq : L = (fun w => ∃ u ∈ words, w = u) := by
    apply GSH.ext
    intro w
    simp only [words, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro t
      exact ⟨w, ⟨mem_boundedWords hl (h w t), t⟩, rfl⟩
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩
      exact hu
  rw [eq]
  exact AtMost.unionList _ _ AtMost.singleton

end GSH
