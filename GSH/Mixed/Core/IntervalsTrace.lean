module

public import GSH.Mixed.Core.Selection

@[expose] public section

/-!
Intervals of a chronological list of successful issues. The only
appointment passed to the next step is the optional installed kind.
A new launch after an appointment need not wait for its announced
target. An unsuccessful appointment creates no successful interval.
-/
set_option autoImplicit false
namespace GSH.Recall

structure Award.Valid (a : Award) (T : Nat) : Prop where
  later : a.born < 2*a.hit
  duration : a.hit ≤ a.born/2+T

inductive Chain (T : Nat) : Nat → Option Kind → List Award → Prop where
  | nil (q : Nat) (owner : Option Kind) : Chain T q owner []
  | add {q owner a next xs}
      (age : Award.Valid a T) (after : 2*q ≤ a.born)
      (held : a.installed → a.born=2*q ∧ owner=some a.kind)
      (child : a.kind=.high → next ≠ some .high)
      (later : Chain T a.hit next xs) : Chain T q owner (a::xs)

namespace Chain
variable {T q v : Nat} {owner : Option Kind} {xs : List Award} {a b : Award}
  (h : Chain T q owner xs)
include h

theorem age (present : a ∈ xs) : a.Valid T ∧ 2*q ≤ a.born := by
  induction h with
  | nil => contradiction
  | @add q owner b next ys old after held child rest ih =>
    rcases List.mem_cons.mp present with eq|tail
    · subst a; exact ⟨old,after⟩
    · obtain ⟨k,before⟩ := ih tail
      have := old.later
      exact ⟨k,by omega⟩

theorem openAfter (present : a∈xs) : q<a.hit := by
  obtain ⟨k,before⟩ := h.age present
  have := k.later
  omega

theorem begin (present : a∈xs) (paid : a.issued q) : owner=some a.kind := by
  cases h with
  | nil => contradiction
  | @add q owner b next ys old after held child rest =>
    rcases List.mem_cons.mp present with eq|tail
    · subst a; exact (held paid.2).2
    · have := old.later
      have := (rest.age tail).2
      have := paid.1
      omega

theorem separate (u : a∈xs) (v : b∈xs) :
    a=b ∨ 2*a.hit ≤ b.born ∨ 2*b.hit ≤ a.born := by
  induction h with
  | nil => contradiction
  | @add q owner c next ys old after held child rest ih =>
    rcases List.mem_cons.mp u with rfl|uu <;> rcases List.mem_cons.mp v with eq|vv
    · exact Or.inl eq.symm
    · exact Or.inr (Or.inl (rest.age vv).2)
    · subst b; exact Or.inr (Or.inr (rest.age uu).2)
    · exact ih uu vv

theorem source (p : a∈xs) (paid : a.issued v) :
    (v=q ∧ owner=some a.kind) ∨ ∃ b, b∈xs ∧ b.hit=v := by
  induction h with
  | nil => contradiction
  | @add q owner b next ys old after held child rest ih =>
    rcases List.mem_cons.mp p with eq|tail
    · subst a
      have := paid.1
      obtain ⟨_,k⟩ := held paid.2
      exact Or.inl ⟨by omega,k⟩
    · right
      rcases ih tail with ⟨e,_⟩|⟨c,m,o⟩
      · exact ⟨b,by simp,e.symm⟩
      · exact ⟨c,List.mem_cons_of_mem _ m,o⟩

theorem vertical (u : a∈xs) (v : b∈xs)
    (issued : b.issued a.hit) (high : a.kind=.high) : b.kind=.low := by
  induction h with
  | nil => contradiction
  | @add q owner c next ys old after held child rest ih =>
    have hit := issued.1
    rcases List.mem_cons.mp u with eq|uu <;> rcases List.mem_cons.mp v with e|vv
    · subst a; subst b
      have := old.later
      omega
    · subst a
      have got := rest.begin vv issued
      have := child high
      cases kind : b.kind with
      | low => rfl
      | high => rw [kind] at got; contradiction
    · subst b
      have := rest.openAfter uu
      have := old.later
      omega
    · exact ih uu vv

def from_empty (h : Chain T q none xs) : Intervals T where
  wins a := a∈xs
  later p := (h.age p).1.later
  duration p := (h.age p).1.duration
  disjoint := h.separate
  fromHit p issued := (h.source p issued).resolve_left (by simp)
  no_repeat := h.vertical

/-- To use an arbitrary starting owner one may mark its producing
event at the initial visit. No earlier step is selected from it. -/
def initial (q : Nat) : Award := ⟨2*(q-1),q,.low,false⟩

theorem seed (positive : 0 < q) (life : 0<T) : Chain T 0 none (initial q::xs) := by
  refine .add ?_ ?_ ?_ ?_ h
  · constructor <;> simp only [initial] <;> omega
  · omega
  · simp [initial]
  · simp [initial]

def history (h : Chain T q owner xs) (positive : 0<q) (life : 0<T) :=
  (h.seed positive life).from_empty

theorem active (start : 0<q) (life : 0<T) (past : q ≤ v) :
    (∃ a, (h.history start life).wins a ∧ a.held v) ↔ ∃ a ∈ xs, a.held v := by
  change (∃ a, a ∈ initial q::xs ∧ a.held v) ↔ _
  constructor
  · rintro ⟨a,all,held⟩
    rcases List.mem_cons.mp all with eq|tail
    · subst a
      have ended : v < q := held.1
      omega
    exact ⟨a,tail,held⟩
  · rintro ⟨a,all,held⟩
    exact ⟨a,List.mem_cons_of_mem _ all,held⟩

end Chain
end GSH.Recall
