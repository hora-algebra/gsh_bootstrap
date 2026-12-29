module

public import GSH.Mixed.Core.Appointment

@[expose] public section

/-!
At a handover the two block origins can differ by an arbitrary
number of visits. From the actual q, block numbers and interrupted
arrival numbers transform by the same offset. No choice of an
absolute timestamp needs to be transmitted.
-/
set_option autoImplicit false
namespace GSH.Recall.Line
variable {A B : Line} {s x q f n : Nat}

theorem Common.earlier (common : A.Common B s) (post : s ≤ q) :
    A.earlier q x=B.earlier q x := by
  apply Nat.le_antisymm
  · apply A.earlier_le.mpr
    rw [common.orbit post]
    exact B.earlier_def _ _
  · apply B.earlier_le.mpr
    rw [← common.orbit post]
    exact A.earlier_def _ _

theorem Common.label (common : A.Common B s) (post : s ≤ q) :
    A.label q x=B.label q x := by
  unfold Line.label
  rw [common.stop,common.earlier post]

theorem Common.arrival (common : A.Common B s) (post : s ≤ q) :
    A.arrival q x=B.arrival q x := by
  unfold Line.arrival
  rw [common.earlier post]

def Through (A : Line) (f q : Nat) : Prop :=
  (∃ n, A.chart.step f n=q) ∨ f=A.next q

theorem Through.blocks (anchor : A.Through f q) (live : q<A.bound) (old : q ≤ x) :
    A.label f x+1=A.label f q+A.label q x := by
  rcases anchor with ⟨i,h⟩|rfl
  · have lo : A.chart.step f i ≤ min (x+1) A.bound := by omega
    rw [A.visit h live,label,label,A.earlier_suffix lo,h]
    omega
  · have zero : A.label (A.next q) q ≤ 0 := by
      apply A.label_le.mpr
      have step : q < A.next q := A.chart.adv q
      exact (show min (q+1) A.bound ≤ A.next q by omega)
    have later := A.earlier_forward (show q < min (x+1) A.bound by omega)
    unfold label at *
    omega

theorem Through.arrival (anchor : A.Through f q) (live : q<A.bound) (old : q < x) :
    A.arrival f x+1=A.label f q+A.arrival q x := by
  rcases anchor with ⟨i,h⟩|rfl
  · have lo : A.chart.step f i ≤ x := by omega
    rw [A.visit h live,Line.arrival,Line.arrival,A.earlier_suffix lo,h]
    omega
  · have zero : A.label (A.next q) q ≤ 0 := by
      apply A.label_le.mpr
      have step : q < A.next q := A.chart.adv q
      exact (show min (q+1) A.bound ≤ A.next q by omega)
    have later := A.earlier_forward old
    unfold Line.arrival
    omega
end GSH.Recall.Line

namespace GSH.Control.Calendar
open GSH.Recall
variable {I J : Type} {E : Episode I} {F : Episode J}
    {A B : Line} {C : Calendar E A} {R : Calendar F B} {s q x t u : Nat}

/-- Only comparisons of positions at q or later are transferred.
Both actual words can carry arbitrary earlier initial histories. -/
structure Frame (C : Calendar E A) (R : Calendar F B) (s q : Nat) : Prop where
  common : A.Common B s
  arrival : s ≤ q
  live : q < A.bound
  left : A.Through C.origin q
  right : B.Through R.origin q

def atMost (C : Calendar E A) (t : Nat) := min (C.stamp t) A.bound

theorem atMost_eq (C : Calendar E A) (t : Nat) :
    C.number (C.atMost t)=E.block t := by
  rw [C.labels]
  unfold number atMost Line.label
  rw [show min (min (C.stamp t) A.bound+1) A.bound=min (C.stamp t+1) A.bound by omega]

namespace Frame
variable (f : C.Frame R s q)
include f

theorem block (late : q ≤ x) :
    C.number x + R.number q=R.number x+C.number q := by
  have := f.left.blocks f.live late
  have := f.right.blocks (by rw [← f.common.stop]; exact f.live) late
  have := f.common.label (x:=x) f.arrival
  unfold number
  omega

theorem step (late : q < x) :
    C.reached x + R.number q=R.reached x+C.number q := by
  have := f.left.arrival f.live late
  have := f.right.arrival (by rw [← f.common.stop]; exact f.live) late
  have := f.common.arrival (x:=x) f.arrival
  unfold number reached
  omega

theorem closure :
    E.block E.stop + R.number q=F.block F.stop+C.number q := by
  have e := C.endAt
  have g := R.endAt
  rw [← C.atMost_eq,← R.atMost_eq]
  unfold atMost
  rw [Nat.min_eq_right e,Nat.min_eq_right g,← f.common.stop]
  exact f.block (Nat.le_of_lt f.live)

/-- Position agreement up to the hard boundary is sufficient.
There is no assumption about length beyond that boundary. -/
theorem events (late : q ≤ R.atMost u) (agree : C.atMost t=R.atMost u) :
    E.block t+R.number q = F.block u+C.number q := by
  rw [← C.atMost_eq,← R.atMost_eq,agree]
  exact f.block late
end Frame
end GSH.Control.Calendar
