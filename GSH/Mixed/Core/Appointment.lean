module

public import GSH.Mixed.Core.HighOffer
public import GSH.Mixed.Core.Causality

@[expose] public section

/-!
Recovering calendar time from the actual incoming trajectory. The
first point can have index zero, or the full-block numbering can
start at any larger number. The last step can be short.
-/
set_option autoImplicit false
namespace GSH.Recall
variable {A : Line} {P : Path A} {s t f x i : Nat}

theorem Line.earlier_suffix (A : Line) (start : A.chart.step f i ≤ x) :
    A.earlier f x = i + A.earlier (A.chart.step f i) x := by
  have eq : i ≤ A.earlier f x := A.chart.time_iff.mp (Nat.le_trans start (A.earlier_def _ _))
  apply Nat.le_antisymm
  · apply A.earlier_le.mpr
    rw [A.chart.step_add]
    exact A.earlier_def _ _
  · have u : A.earlier (A.chart.step f i) x ≤ A.earlier f x-i := by
      apply A.earlier_le.mpr
      rw [← A.chart.step_add,Nat.add_sub_of_le eq]
      exact A.earlier_def _ _
    omega

theorem Line.earlier_forward (A : Line) (prior : f < x) :
    A.earlier f x = 1+A.earlier (A.next f) x := by
  by_cases h : A.next f ≤ x
  · exact A.earlier_suffix (i:=1) (f:=f) h
  · have hi : A.earlier f x ≤ 1 := A.earlier_le.mpr (show x ≤ A.next f by omega)
    have lo : 0<A.earlier f x := A.lt_earlier.mpr prior
    have zero : A.earlier (A.next f) x ≤ 0 := A.earlier_le.mpr (show x ≤ A.next f by omega)
    omega

theorem Path.incoming (through : P.Span s (t-1)) (later : s<t) (real : t ≤ P.last) :
    A.earlier (P.time s) (P.time t)=t-s := by
  have last := through.finish
  have order := P.strict (i:=t-1) (j:=t) (by omega) real
  have old : t-1-s < A.earlier (P.time s) (P.time t) := by
    apply A.lt_earlier.mpr
    rwa [←last]
  have fresh : A.earlier (P.time s) (P.time t) ≤ (t-1-s)+1 := by
    apply A.earlier_le.mpr
    rw [A.chart.step_succ,←last]
    have := P.upper (t-1) (by omega)
    rw [show t-1+1=t by omega] at this
    exact this
  omega
end GSH.Recall

namespace GSH.Control.Calendar
open GSH.Recall
variable {I : Type} {A : Line} {P : Path A} {s t : Nat}
  {E : Episode I} {u : I} {C : Calendar E A}

def Anchor (C : Calendar E A) (P : Path A) (s : Nat) : Prop :=
  C.origin=P.time s ∧ C.offset+1=s ∨
    C.origin=A.next (P.time s) ∧ C.offset=s

theorem Anchor.dating (anchor : C.Anchor P s)
    (through : P.Span s (t-1)) (later : s<t) (real : t ≤ P.last)
    (hit : C.stamp (E.hits u)=P.time t) :
    C.reached (C.stamp (E.hits u))=t := by
  have count := Path.incoming through later real
  rw [hit,reached,Line.arrival]
  rcases anchor with ⟨x,z⟩|⟨x,z⟩
  · rw [x]
    omega
  · have shift := A.earlier_forward (P.strict later real)
    rw [x]
    omega

theorem Anchor.start (anchor : C.Anchor P s) (real : s ≤ P.last)
    (fresh : P.time s ≤ C.stamp (E.beginAt u)) :
    s ≤ E.start u := by
  rw [C.initial,number]
  rcases anchor with ⟨x,z⟩|⟨x,z⟩
  · have low : 0<A.label C.origin (C.stamp (E.beginAt u)) :=
      A.lt_label.mpr ⟨by simpa [x] using fresh,by simpa [x] using P.live s real⟩
    omega
  · omega
end GSH.Control.Calendar
