module

public import GSH.Mixed.Core.Naming

@[expose] public section

/-!
Paths with arbitrary intervening general and on-orbit payments.
Positions in a path are finite visit numbers 0 through last.
The operation at visit j reads earlier entries with the floor held
after visit j−1. A general payment cannot use an earlier entry.
After clearance at j, a genuine post at j is inserted as usual.

The retrospective short list is separate. It is permitted to be
arbitrary at a general hit except for its new visit and must shift
normally between such hits.
-/
set_option autoImplicit false

namespace GSH.Recall
open Line

structure Path (A : Line) where
  last : Nat
  time : Nat → Nat
  live : ∀ i, i ≤ last → time i < A.bound
  atSite : ∀ i, i ≤ last → A.site (time i)
  general : Nat → Bool
  growing : ∀ i, i < last → time i < time (i+1)
  upper : ∀ i, i < last → time (i+1) ≤ A.next (time i)
  complete : ∀ i, i < last → general (i+1) = false → time (i+1) = A.next (time i)
  floor : Nat → Nat
  feasible : ∀ i, i ≤ last → floor i ≤ i
  restrict : ∀ i, i < last → floor i ≤ floor (i+1)
  drop : ∀ i, i ≤ last → general i → floor i = i
  recent : Nat → Nat → Option Nat
  newest : ∀ i, i ≤ last → recent i 0 = some (time i)
  older : ∀ i, i < last → general (i+1) = false →
    ∀ a, recent (i+1) (a+1) = recent i a

namespace Path
variable {A B : Line} (P : Path A)

theorem order {i j : Nat} (h : i ≤ j) (inside : j ≤ P.last) : P.time i ≤ P.time j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j e ih =>
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (P.growing j inside))

theorem strict {i j : Nat} (h : i < j) (inside : j ≤ P.last) : P.time i < P.time j :=
  Nat.lt_of_lt_of_le (P.growing i (Nat.lt_of_lt_of_le h inside)) (P.order h inside)

theorem index_eq {i j : Nat} (li : i ≤ P.last) (lj : j ≤ P.last)
    (equal : P.time i = P.time j) : i = j := by
  by_cases l : i < j
  · have := P.strict l lj; omega
  by_cases r : j < i
  · have := P.strict r li; omega
  omega

theorem floors {i j : Nat} (h : i ≤ j) (inside : j ≤ P.last) : P.floor i ≤ P.floor j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j e ih => exact Nat.le_trans (ih (by omega)) (P.restrict j inside)

theorem no_skip {c i : Nat} (post : A.chart.compulsory c)
    (k : i < P.last) (before : P.time i < c) : P.time (i+1) ≤ c :=
  Nat.le_trans (P.upper i k) (post _ before)

theorem passage {c i j : Nat} (post : A.chart.compulsory c)
    (ij : i ≤ j) (inside : j ≤ P.last)
    (before : P.time i ≤ c) (after : c ≤ P.time j) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ P.time k = c := by
  by_cases now : P.time i = c
  · exact ⟨i,Nat.le_refl _,ij,now⟩
  have lt : i < j := by
    by_cases e : i = j
    · subst j; omega
    · omega
  have through := P.no_skip post (Nat.lt_of_lt_of_le lt inside) (Nat.lt_of_le_of_ne before now)
  obtain ⟨k,a,b,e⟩ := passage post lt inside through after
  exact ⟨k,by omega,b,e⟩
termination_by j-i

/-- Uninterrupted orbit, allowing arbitrary on-orbit operations. -/
structure Span (i j : Nat) : Prop where
  order : i ≤ j
  inside : j ≤ P.last
  regular : ∀ k, i < k → k ≤ j → P.general k = false

structure Reachable (i j : Nat) : Prop where
  order : i < j
  inside : j ≤ P.last
  regular : P.general j = false
  accessible : P.floor (j-1) ≤ i

/-- A successful cache witness uses a genuine post and its exact age.
The lower R bound is checked separately from the upper d bound. -/
structure Witness (R d i j : Nat) : Prop extends P.Reachable i j where
  raw : A.post (P.time i)
  mature : R ≤ j-i
  young : j-i < d

variable {P}

theorem Reachable.tail {i j k : Nat} (can : P.Reachable i j)
    (early : i ≤ k) (later : k < j) : P.Reachable k j :=
  ⟨later,can.inside,can.regular,Nat.le_trans can.accessible early⟩

theorem Reachable.span {i j : Nat} (can : P.Reachable i j) : P.Span i j := by
  refine ⟨Nat.le_of_lt can.order,can.inside,?_⟩
  intro k after before
  by_cases eq : k = j
  · rw [eq]; exact can.regular
  have endj := can.inside
  have prev := P.floors (i:=k) (j:=j-1) (by omega) (by omega)
  have past := can.accessible
  cases h : P.general k with
  | false => rfl
  | true =>
    have := P.drop k (by omega) h
    omega

theorem Reachable.previous {i j k : Nat} (can : P.Reachable i j)
    (after : i < k) (before : k ≤ j) : P.Reachable i k := by
  have endj := can.inside
  exact ⟨after,by omega,can.span.regular _ after before,
    Nat.le_trans (P.floors (by omega) (by omega)) can.accessible⟩

theorem Span.narrow {i j k m : Nat} (s : P.Span i j)
    (a : i ≤ k) (b : k ≤ m) (c : m ≤ j) : P.Span k m :=
  ⟨b,Nat.le_trans c s.inside,
    fun t kt tm => s.regular t (Nat.lt_of_le_of_lt a kt) (Nat.le_trans tm c)⟩

theorem Span.one {i j t : Nat} (s : P.Span i j) (lo : i ≤ t) (hi : t < j) :
    P.time (t+1) = A.next (P.time t) :=
  P.complete _ (Nat.lt_of_lt_of_le hi s.inside) (s.regular _ (by omega) hi)

theorem Span.orbit {i j a : Nat} (s : P.Span i j) (t : i+a ≤ j) :
    P.time (i+a) = A.chart.step (P.time i) a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [←Nat.add_assoc, s.one (by omega) (by omega), ih (by omega)]
    rfl

theorem Span.finish {i j : Nat} (s : P.Span i j) :
    P.time j = A.chart.step (P.time i) (j-i) := by
  have h := s.orbit (a:=j-i) (by have := s.order; omega)
  rwa [Nat.add_sub_of_le s.order] at h

theorem Span.recent {i j a : Nat} (s : P.Span i j) (age : i+a ≤ j) :
    P.recent j a = some (P.time (j-a)) := by
  induction a generalizing j with
  | zero => exact P.newest _ s.inside
  | succ a ih =>
    cases j with
    | zero => omega
    | succ j =>
      have in' := s.inside
      rw [P.older _ in' (s.regular _ (by omega) (Nat.le_refl _))]
      rw [show j+1-(a+1) = j-a by omega]
      exact ih (s.narrow (m:=j) (Nat.le_refl i) (by omega) (by omega)) (by omega)

theorem Witness.orbit {R d i j : Nat} (w : P.Witness R d i j) :
    A.chart.step (P.time i) (j-i) = P.time j := w.toReachable.span.finish.symm

theorem Witness.post {R d i j : Nat} (w : P.Witness R d i j) :
    A.chart.compulsory (P.time i) :=
  A.must (P.live i (Nat.le_trans (Nat.le_of_lt w.order) w.inside)) w.raw

/-- Absolute-time lookup using the pre-hit floor, with a one-based
ordinal. No use of a distinct retrospective list here. -/
def peek {M : Type} (P : Path A) (entry : Nat → Option M)
    (d j a : Nat) : Option M :=
  if 0 < a ∧ a < d ∧ a ≤ j ∧ P.floor (j-1) ≤ j-a ∧ P.general j = false then
    entry (P.time (j-a))
  else none

theorem Reachable.lookup {M : Type} {i j d a : Nat} (w : P.Reachable i j)
    (positive : 0 < a) (young : a < d) (age : a ≤ j-i) (entry : Nat → Option M) :
    P.peek entry d j a = entry (P.time (j-a)) := by
  have := w.accessible
  have := w.order
  exact ite_eq_left ⟨positive,young,by omega,by omega,w.regular⟩

theorem Witness.lookup {M : Type} {R d i j : Nat} (w : P.Witness R d i j)
    (entry : Nat → Option M) :
    P.peek entry d j (j-i) = entry (P.time i) := by
  have := w.order
  rw [w.toReachable.lookup (by omega) w.young (Nat.le_refl _) entry,
    show j-(j-i) = i by omega]

end Path
end GSH.Recall
