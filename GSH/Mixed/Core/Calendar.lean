module

public import GSH.Mixed.Core.BlockClock
public import GSH.Mixed.Core.Disclosure
public import GSH.Mixed.Core.Veto
public import GSH.Mixed.Core.Hard

@[expose] public section

/-!
Deriving the time input for opposition, prefix tests and vetoes
from actual ordinary designations and the terminal cutoff. There
is no assumption that the hit block is its actual arrival number.
-/
set_option autoImplicit false
namespace GSH.Control
open GSH.Recall

/-- stamp maps ordered events to actual letter coordinates.
The stop is a virtual event after all ordinary payments. A real
terminal likewise occurs in the special closure at or beyond bound.
By construction stamp can have ties, and block has many more ties. -/
structure Calendar {I : Type} (E : Episode I) (P : Line) where
  origin : Nat
  offset : Nat
  stamp : Nat → Nat
  legal : origin < P.bound → P.site origin
  order : ∀ {a b}, a ≤ b → stamp a ≤ stamp b
  labels : ∀ t, E.block t = offset + P.label origin (stamp t)
  endAt : P.bound ≤ stamp E.stop

variable {I : Type} {E : Episode I} {P : Line} {δ g n t i j y d s a lag : Nat}
    {u v : I} {C : Calendar E P}

namespace Calendar
def number (C : Calendar E P) (x : Nat) := C.offset + P.label C.origin x
def finish (C : Calendar E P) := C.offset+P.closing C.origin
def reached (C : Calendar E P) (x : Nat) := C.offset+P.arrival C.origin x

theorem initial (C : Calendar E P) (u : I) :
    E.start u = C.number (C.stamp (E.beginAt u)) := C.labels _

theorem final (C : Calendar E P) : E.block E.stop = C.finish := by
  have := C.endAt
  rw [C.labels,P.finish (by omega)]
  rfl

theorem inside (C : Calendar E P) (live : C.stamp i < P.bound) : i < E.stop := by
  apply Nat.lt_of_not_le
  intro late
  have := C.order late
  have := C.endAt
  omega

theorem limit (C : Calendar E P) (metric : P.Measured δ g)
    (bound : P.clock δ (min y P.bound) ≤ P.clock δ (C.stamp (E.beginAt u))+5*(n*δ)) :
    C.number y ≤ E.start u+n+1 := by
  have := P.across metric C.legal bound
  rw [C.initial]
  unfold number
  omega

theorem duration (C : Calendar E P) (metric : P.Measured δ g)
    (bound : P.clock δ (min (C.stamp (E.finish u)) P.bound) ≤
      P.clock δ (C.stamp (E.beginAt u))+5*(n*δ)) : E.last u ≤ E.start u+n+1 := by
  unfold Episode.last
  rw [C.labels]
  exact C.limit metric bound

theorem cutoff (C : Calendar E P) (test : P.Fewer y d P.bound)
    (before : C.number y ≤ E.start u+n) :
    E.block E.stop ≤ E.start u+n+d := by
  have := P.cap (f:=C.origin) test
  rw [C.final]
  unfold finish
  unfold number at before
  omega

theorem terminal (C : Calendar E P) (test : P.Fewer y d P.bound)
    (before : C.number y ≤ E.start u+n)
    (bound : n+d ≤ E.T) (kind : E.role u ≠ .visit)
    (hit : E.hits u=E.stop) (late : E.finish u<E.stop) :
    E.Timely u := by
  have := C.cutoff test before
  exact ⟨by omega,by omega,fun x => False.elim (kind x),fun _ => by omega⟩

theorem carried_terminal (C : Calendar E P) (test : P.Fewer y d P.bound)
    (older : y ≤ C.stamp (E.beginAt u))
    (bound : d ≤ E.T) (kind : E.role u=.old)
    (hit : E.hits u=E.stop) (late : E.finish u<E.stop) :
    E.Timely u := by
  have before : C.number y ≤ E.start u+0 := by
    rw [C.initial,Nat.add_zero]
    exact Nat.add_le_add_left (P.label_mono older) _
  exact C.terminal test before (by omega) (by rw [kind]; decide) hit late

end Calendar

/-- The first usable site s has already been specified by the
counting convention. An installation uses its issuing site as s
and its *residual* count n. Ordinary fields are never available
to a hypothetical prepayment test on a different trajectory. -/
structure Issue (C : Calendar E P) (δ : Nat) (u : I) (s n : Nat) : Prop where
  ordinary : E.terminal u=false
  basis : P.Based C.origin s
  order : E.last u ≤ C.number s
  start : C.number s ≤ E.start u+1000
  name : P.Plan δ s (C.stamp (E.hits u)) n (E.general u)
  positive : 0<n
  high : E.role u=.visit → E.H ≤ n

namespace Issue
variable (pay : Issue C δ u s n) (metric : P.Measured δ g)
include pay metric

theorem reference : C.number s+n ≤ E.hit u ∧ E.hit u ≤ C.number s+n+400 := by
  have := pay.name.time metric pay.basis
  unfold Episode.hit
  rw [C.labels]
  unfold Calendar.number
  omega

theorem age : E.last u+n ≤ E.hit u ∧ E.hit u ≤ E.start u+n+1400 := by
  have := pay.reference metric
  have := pay.order
  have := pay.start
  omega

theorem timely : E.Timely u := by
  have born : E.start u ≤ E.last u := E.monotone (E.ordered u)
  have old := pay.age metric
  have := pay.positive
  have active : E.finish u < E.hits u := by
    apply Nat.lt_of_not_le
    intro earlier
    have short : E.hit u ≤ E.last u := E.monotone earlier
    omega
  refine ⟨active,Nat.le_of_lt (C.inside pay.name.live),?_,?_⟩
  · intro high
    have := pay.high high
    omega
  · intro endAt
    rw [pay.ordinary] at endAt
    contradiction

/-- For an on-orbit target every earlier high column is completed.
The event separation applies to visits, not to all the ordered steps
that may coincide in coordinates with the payment itself. -/
theorem openAt (wait : E.role u≠.old → E.K+lag ≤ n)
    (strict : ∀ v, E.role v=.visit → E.beginAt v<E.hits u →
      C.stamp (E.beginAt v)<C.stamp (E.hits u)) :
    E.Opening u (E.hits u) lag := by
  refine ⟨pay.timely metric,rfl,pay.ordinary,?_,?_⟩
  · by_cases installed : E.role u=.old
    · exact Or.inl installed
    have := wait installed
    have := pay.age metric
    have born : E.start u ≤ E.last u := E.monotone (E.ordered u)
    right
    change E.start u+E.K+lag ≤ E.hit u
    omega
  · intro regular v high order
    obtain ⟨k,atVisit⟩ := pay.name.atAVisit pay.basis regular
    rw [C.initial,C.labels]
    exact Nat.add_lt_add_left
      (P.before_visit atVisit pay.name.live (strict v high order)) _

theorem lifespan {h : Nat} (large : 2000 ≤ h) (maximal : n ≤ 30*h) :
    C.reached (C.stamp (E.hits u)) ≤ E.start u+31*h := by
  have := (pay.age metric).2
  have arrival := P.arrive C.origin pay.name.live
  unfold Episode.hit at *
  rw [C.labels] at *
  unfold Calendar.reached
  omega

end Issue

namespace Book
variable {B : Book I} {e : Nat} {cal : Calendar (B.E e) P}

/-- The reserve to the reference is a condition at issue. The
geometry then gives all four inequalities through the actual hit.
They suffice before deciding whether this record won. -/
theorem of_general (metric : P.Measured δ g)
    (issue : Issue cal δ u s n)
    (hit : (B.E e).Wins u) (format : (B.E e).general u)
    (count : B.limit.K ≤ n) (c : 400 ≤ B.limit.c)
    (ref : B.ref e u = cal.number s+n)
    (segment : ∀ t, (B.E e).start u < t → t ≤ cal.reached (cal.stamp ((B.E e).hits u)) →
      B.pre t=e) :
    B.Incoming e u (cal.reached (cal.stamp ((B.E e).hits u))) := by
  have born : (B.E e).start u ≤ (B.E e).last u := (B.E e).monotone ((B.E e).ordered u)
  have range := issue.reference metric
  have := issue.order
  have time : (B.E e).hit u=cal.offset+P.label cal.origin (cal.stamp ((B.E e).hits u)) := cal.labels _
  have arrival := P.arrive cal.origin issue.name.live
  unfold Calendar.reached
  exact ⟨hit,issue.ordinary,format,by omega,by omega,by omega,by omega,by omega,segment⟩

end Book
end GSH.Control
