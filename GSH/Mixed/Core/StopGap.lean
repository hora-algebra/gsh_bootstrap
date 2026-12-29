module

public import GSH.Mixed.Core.Calendar

@[expose] public section

/-!
The slot and terminal bounds through a possible mate, including
an old post at an intervening seal. The geometry inputs consist
of the actual long pure run at the second end, its center and
its bounded displacement from the slot, or the corresponding
close early stop. No hypothesis on a visit frequency is needed.
-/
set_option autoImplicit false
namespace GSH.Recall.Line
variable {P : Line} {δ g x y z b : Nat}

theorem quiet (none : ∀ t, y ≤ t → t < z → ¬ P.site t) :
    P.clock δ (min z P.bound) ≤ P.clock δ y+40*δ := by
  have loc : min z P.bound ≤ P.pick y := by
    have chosen : IsFirst P.site P.bound y (P.pick y) := search _ _ _
    have := chosen.lower
    apply Nat.le_of_not_lt
    intro early
    exact none (P.pick y) (by omega) (by omega) (chosen.yes (by omega))
  exact Nat.le_trans (P.ordered δ loc) (P.wait_cost δ y)

theorem ending (P : Line) (x y : Nat) (near : y ≤ x+b) :
    P.clock δ y ≤ P.clock δ x+b := by
  by_cases old : y ≤ x
  · have := P.ordered δ old; omega
  · have := P.at_most δ (show x ≤ y by omega); omega

end GSH.Recall.Line

namespace GSH.Sites
open GSH.Recall GSH.Control
variable {s : Scale} {A : Type} {f : Nat → A} {c z x a y : Nat} {T : Raw s}

/-- x denotes the opening slot and a the start of a sufficiently
long final pure run. On a single V take this on V. For a pair use
the earlier U slot with the true V. -/
structure EndStrip (B : Ends s f T) (x c : Nat) : Prop where
  center : T.center c
  gap : ∃ a, a ≤ x+108*s.δ ∧ Low s f a (B.br c)

namespace EndStrip
variable {B : Ends s f T} (tail : EndStrip B x c) (M : Signals s f T)
include tail M

theorem cost : T.line.clock s.δ (min (place s c) T.line.bound) ≤
    T.line.clock s.δ x+150*s.δ := by
  obtain ⟨u,short,low⟩ := tail.gap
  have none : ∀ t, u+s.δ+10*s.R ≤ t → t < place s c → ¬ T.line.site t :=
    fun t l r h => B.before M tail.center low l r ((T.detected _).mp h)
  have a := Line.quiet (δ:=s.δ) none
  have := s.enough
  have := T.line.ending (δ:=s.δ) (b:=110*s.δ) x (u+s.δ+10*s.R) (by omega)
  omega

theorem through (early : y ≤ place s c) :
    T.line.clock s.δ (min y T.line.bound) ≤ T.line.clock s.δ x+150*s.δ := by
  exact Nat.le_trans (T.line.ordered _ (by omega)) (tail.cost M)

theorem declared (atSite : T.line.site y) (early : x ≤ y)
    (pre : ∃ a, a+s.δ+10*s.R ≤ x ∧ Low s f a (B.br c)) :
    place s c ≤ y ∧ c+4*s.R ≤ y := by
  obtain ⟨u,small,low⟩ := pre
  have h : place s c ≤ y := Nat.le_of_not_lt
    (fun before => B.before M tail.center low (by omega) before ((T.detected _).mp atSite))
  unfold place at *
  have := s.enough
  omega

variable {I : Type} {E : Episode I} {u : I}
    (C : Calendar E T.line) (whereAt : C.stamp (E.beginAt u)=x)

include whereAt in
theorem blocks : C.number (place s c) ≤ E.start u+31 := by
  apply C.limit (n:=30) (T.measured (B.valid M))
  rw [whereAt]
  have := tail.cost M
  omega

include whereAt in
theorem fresh_terminal {d : Nat}
    (test : T.line.Fewer (place s c) d T.line.bound)
    (bound : 31+d ≤ E.T) (slot : E.role u=.slot)
    (hit : E.hits u=E.stop) (late : E.finish u<E.stop) :
    E.Timely u := by
  exact C.terminal test (tail.blocks M C whereAt) bound (by rw [slot]; decide) hit late

/- Through a soft pair or an ordinary slot no opposite later
launch can arrive while this offer is waiting for its low finish. -/
include whereAt in
theorem gap_clear {v : I} (limit : C.stamp (E.finish u) ≤ place s c)
    (slot : E.role u=.slot)
    (past : ∀ j, E.finish j < E.beginAt u → ¬E.near j u → E.past u j)
    (reserve : 31+E.K < E.H)
    (w : E.Wins v) (after : E.beginAt u<E.hits v) (early : E.hits v ≤ E.finish u) :
    False := by
  have d : E.last u ≤ E.start u+30+1 := by
    apply C.duration (n:=30) (T.measured (B.valid M))
    rw [whereAt]
    have := tail.through M limit
    omega
  exact E.gap_clear slot past (by omega) w after early

end EndStrip
end GSH.Sites

namespace GSH.Control.Calendar
open GSH.Recall
variable {I : Type} {E : Episode I} {P : Line} {u : I} {δ g : Nat}

/-- Both a direct closing with no earlier mate and a pair from a
soft U into a closing V satisfy this distance to the early stop.
The date of the final event itself may be arbitrarily far away. -/
theorem hard (C : Calendar E P) (metric : P.Measured δ g)
    (close : P.bound ≤ C.stamp (E.beginAt u)+210*δ)
    (room : 43 ≤ E.T)
    (slot : E.role u=.slot)
    (past : ∀ j, E.finish j < E.beginAt u → ¬E.near j u → E.past u j)
    (atEnd : E.finish u=E.stop) :
    ∀ v, E.Wins v → E.beginAt u < E.hits v → False := by
  have short := P.ending (δ:=δ) _ _ close
  have cut : min (C.stamp (E.finish u)) P.bound=P.bound := by
    rw [atEnd]
    exact Nat.min_eq_right C.endAt
  have span : E.last u ≤ E.start u+42+1 := by
    apply C.duration (n:=42) metric
    rw [cut]
    omega
  unfold Episode.last at span
  rw [atEnd] at span
  exact E.hard_clear slot past atEnd (by omega)

end GSH.Control.Calendar
