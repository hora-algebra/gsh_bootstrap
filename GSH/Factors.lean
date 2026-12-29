module

public import GSH.Language

@[expose] public section

/-!
The outer induction of Chapter 29. A right-hand witness is local to its
factor. It is never an argument of the preceding sending predicate.
-/

set_option autoImplicit false
namespace GSH

variable {α V R : Type}

/-- The left injection is a genuine beginning. The right injection represents
a choice of a receiving witness at the beginning of an ordinary factor. -/
structure System (α V R : Type) where
  send : V ⊕ R → Lang α
  finish : V ⊕ R → V → Lang α
  pad : Lang α
  value : V ⊕ R → Word α → V

namespace System

variable (S : System α V R)

def middle : Lang α := fun w => ∃ r, S.send (.inr r) w
def last (y : V) : Lang α := fun w => ∃ r, S.finish (.inr r) y w
def dictionary : Lang α := either S.middle S.pad

def graph (x y : V) : Lang α :=
  either (S.finish (.inl x) y)
    (join (S.send (.inl x)) (join (Iter S.dictionary) (S.last y)))

/-- The first ordinary factor at or after a reception makes its own choice.
Everything after a sending factor here is unrestricted. -/
def begins (r : R) (w : Word α) : Prop :=
  (∃ y, S.finish (.inr r) y w) ∨
  (∃ u v, S.send (.inr r) u ∧ w = u ++ v)

/-- A legal chain includes an arbitrary sequence of pads at each contact.
Its output is the terminal claim only. -/
inductive Chain : V ⊕ R → Word α → V → Prop
  | endHere {i y w} (h : S.finish i y w) : Chain i w y
  | next {i r u z w y} (a : S.send i u) (b : Iter S.pad z)
          (c : Chain (.inr r) w y) : Chain i (u ++ (z ++ w)) y

theorem begins_of_chain {r : R} {w : Word α} {y : V}
    (h : S.Chain (.inr r) w y) : S.begins r w := by
  cases h with
  | endHere k => exact Or.inl ⟨_, k⟩
  | next a _ _ => exact Or.inr ⟨_, _, a, rfl⟩

/-- The marked interpretation after its very first ordinary word. -/
def remainder (y : V) (w : Word α) : Prop :=
  ∃ z t r, Iter S.pad z ∧ S.Chain (.inr r) t y ∧ w = z ++ t

theorem extract_remainder {y : V} {m q : Word α}
    (hm : Iter S.dictionary m) (hq : S.last y q) :
    S.remainder y (m ++ q) := by
  induction hm with
  | nil =>
    obtain ⟨r, k⟩ := hq
    exact ⟨[], q, r, .nil, .endHere k, rfl⟩
  | @cons p w hp _ ih =>
    obtain ⟨z, t, r, hz, ht, hwt⟩ := ih
    rw [List.append_assoc, hwt]
    rcases hp with ⟨r', hr'⟩ | hpad
    · exact ⟨[], _, r', .nil, .next hr' hz ht, rfl⟩
    · exact ⟨p ++ z, t, r, .cons hpad hz, ht, (List.append_assoc ..).symm⟩

theorem chain_of_graph {x y : V} {w : Word α}
    (h : S.graph x y w) : S.Chain (.inl x) w y := by
  rcases h with direct | ⟨u, v, hu, ⟨m, q, hm, hq, rfl⟩, rfl⟩
  · exact .endHere direct
  · obtain ⟨z, t, _, hz, ht, e⟩ := S.extract_remainder hm hq
    rw [e]
    exact .next hu hz ht

theorem erase_middle {r : R} {w : Word α} {y : V}
    (h : S.Chain (.inr r) w y) :
    join (Iter S.dictionary) (S.last y) w := by
  have m : ∀ (i : V ⊕ R) v t, S.Chain i v t → (∀ r, i = .inr r →
          join (Iter S.dictionary) (S.last t) v) := by
    intro j v t c
    induction c with
    | endHere h =>
      rintro r rfl
      exact ⟨[], _, .nil, ⟨r,h⟩, rfl⟩
    | @next i s u z w y a b _ ih =>
      rintro r rfl
      obtain ⟨k,q,hk,hq,rfl⟩ := ih s rfl
      have hz : Iter S.dictionary z := b.mono (fun _ ht => .inr ht)
      exact ⟨_, q, .cons (.inl ⟨r,a⟩) (hz.append hk), hq, by simp⟩
  exact m _ _ _ h _ rfl

theorem graph_of_chain {x y : V} {w : Word α}
    (h : S.Chain (.inl x) w y) : S.graph x y w := by
  cases h with
  | endHere k => exact Or.inl k
  | @next i r u z v y a b c =>
    obtain ⟨k, q, hk, hq, rfl⟩ := S.erase_middle c
    have hz : Iter S.dictionary z := b.mono (fun _ ht => .inr ht)
    exact .inr ⟨u, _, a, ⟨_, q, hz.append hk, hq, (List.append_assoc ..).symm⟩, rfl⟩

/-- Only a comparison on the particular suffix is required, even when the
two interpretations at the contact come from different semantic histories. -/
structure Sound : Prop where
  close : ∀ i y w, S.finish i y w → S.value i w = y
  contact : ∀ i u z r w, S.send i u → Iter S.pad z → S.begins r w →
    S.value i (u ++ (z ++ w)) = S.value (.inr r) w

theorem result_of_chain (s : S.Sound) {i : V ⊕ R} {w : Word α} {y : V}
    (h : S.Chain i w y) : S.value i w = y := by
  induction h with
  | endHere h => exact s.close _ _ _ h
  | next a b c ih =>
    exact (s.contact _ _ _ _ _ a b (S.begins_of_chain c)).trans ih

/-- Progress on a chosen domain of admissible interpretations.
The test at a terminal step requires some result, without prescribing it. -/
structure Progress (admitFrom : V ⊕ R → Lang α) : Prop where
  initial : ∀ x w, admitFrom (.inl x) w
  step : ∀ i w, admitFrom i w →
    (∃ y, S.finish i y w) ∨
    ∃ u z t r, S.send i u ∧ Iter S.pad z ∧ w = u ++ (z ++ t) ∧
             0 < u.length ∧ admitFrom (.inr r) t

theorem exists_chain {admitFrom : V ⊕ R → Lang α}
    (c : S.Progress admitFrom) (i : V ⊕ R) (w : Word α) (hw : admitFrom i w) :
    ∃ y, S.Chain i w y := by
  rcases c.step i w hw with ⟨y, ht⟩ | ⟨u,z,t,r,hu,hz,e,hu',ht⟩
  · exact ⟨_, .endHere ht⟩
  · have smaller : t.length < w.length := by
      rw [e, List.length_append, List.length_append]
      omega
    obtain ⟨y, hy⟩ := exists_chain c (.inr r) t ht
    rw [e]
    exact ⟨y, .next hu hz hy⟩
termination_by w.length

theorem graph_iff {admitFrom : V ⊕ R → Lang α} (s : S.Sound)
    (c : S.Progress admitFrom) (x y : V) (w : Word α) :
    S.graph x y w ↔ S.value (.inl x) w = y := by
  constructor
  · intro h
    exact S.result_of_chain s (S.chain_of_graph h)
  · intro h
    obtain ⟨t, ht⟩ := S.exists_chain c _ _ (c.initial x w)
    have eq : y = t := h.symm.trans (S.result_of_chain s ht)
    rw [eq]
    exact S.graph_of_chain ht

structure Bounded (n : Nat) : Prop where
  send : ∀ i w, S.send i w → w.length ≤ n
  finish : ∀ i y w, S.finish i y w → w.length ≤ n
  pad : ∀ w, S.pad w → w.length ≤ n

theorem graph_height (enum : Listed α) {n : Nat} (b : S.Bounded n)
    (x y : V) : AtMost 1 (S.graph x y) := by
  have hd : AtMost 0 S.dictionary := by
    apply bounded_expr enum _ n
    rintro w (⟨r,h⟩ | h)
    · exact b.send _ w h
    · exact b.pad w h
  have hl : AtMost 0 (S.last y) := by
    apply bounded_expr enum _ n
    rintro w ⟨r,h⟩
    exact b.finish _ _ _ h
  have hp := bounded_expr enum _ n (b.send (.inl x))
  have he := bounded_expr enum _ n (b.finish (.inl x) y)
  exact (he.up (by decide)).sum
    ((hp.up (by decide)).cat (hd.star.cat (hl.up (by decide))))

end System
end GSH
