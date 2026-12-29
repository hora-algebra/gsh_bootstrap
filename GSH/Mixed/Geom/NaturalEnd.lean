module

public import GSH.Mixed.Geom.FiniteSchedule

@[expose] public section

/-!
A terminal collar retaining the natural end. The certificate is
on the tape *before* simultaneous bridge marks. We prove the
mark is absent, its actual break is this natural end, and the
designated and ordinary aligned centers agree.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {B : Timeline T R s C L D'}
  {a b k x y z i n t u : Nat} {P : Tiling s} {o o' : Int}

open Tape
variable {w : Word α} {F : Run α} {j : Fin (3*g.d+1)} {v : Tape α M D g.d}

def lastGap (R : Raw α g) (F : Run α) (x : Nat) (j : Fin (3*g.d+1)) :=
  x+j.val+(F.hi-F.stop R)

structure NaturalEnd (A : Timeline T R s C L D) (F : Run α) (w : Word α)
    (x : Nat) (j : Fin (3*g.d+1)) (v : Tape α M D g.d) : Prop where
  valid : F.Yes R w 1
  out : Active A.text x
  delayFull : j.val≤delay v
  actual : ∀ i, lastGap R F x j-100*s.R ≤ i → i<lastGap R F x j →
    base T R.letter A.text i =
      (F.f ((F.hi:Int)+(i:Int)-lastGap R F x j),none)
  fails : base T R.letter A.text (lastGap R F x j) ≠ (F.f F.hi,none)

namespace NaturalEnd
variable (h : NaturalEnd A F w x j v)
include h

theorem bounds : 100*s.R ≤ x ∧ x ≤ lastGap R F x j ∧ lastGap R F x j ≤ x+4*g.d := by
  have := h.valid.inner (Nat.le_refl _)
  have := h.valid.small
  have := h.out.before A.syntax_ok
  have := A.space.facts
  have := j.isLt
  unfold lastGap
  omega

theorem clean : Clean (base T R.letter A.text)
    (lastGap R F x j-100*s.R) (lastGap R F x j) F.q := by
  refine ⟨fun i lo hi => by rw [h.actual i lo hi],?_⟩
  intro i lo hi
  rw [h.actual _ (by omega) hi,h.actual _ lo (by omega),
    show (F.hi:Int)+((i+F.q:Nat):Int)-lastGap R F x j =
      (F.hi:Int)+i-lastGap R F x j+F.q by omega,h.valid.support.primitive.2.1]

theorem failure : base T R.letter A.text (lastGap R F x j) ≠
    base T R.letter A.text (lastGap R F x j-F.q) := by
  have := h.valid.positive
  have := h.valid.small
  have := h.bounds
  have := A.space.facts
  rw [h.actual (lastGap R F x j-F.q) (by omega) (by omega),
    show (F.hi:Int)+((lastGap R F x j-F.q:Nat):Int)-lastGap R F x j =
      (F.hi:Int)-F.q by omega]
  have e := h.valid.support.primitive.2.1 ((F.hi:Int)-F.q)
  rw [Int.sub_add_cancel] at e
  rw [←e]
  exact h.fails

theorem no_mark : ¬bridge T R.letter A.text x := by
  have := h.bounds
  have := A.space.facts
  exact no_extra (by omega) h.valid.positive h.valid.small (by omega) (by omega)
    (h.clean.inside (by omega) (Nat.le_refl _)).period h.failure

theorem same (lo : lastGap R F x j-100*s.R ≤ i) (hi : i≤lastGap R F x j) :
    A.observed i = base T R.letter A.text i := by
  change signal T R.letter A.text i=_
  by_cases eq : i=x
  · subst i
    exact ite_eq_right h.no_mark
  apply signal_ext
  intro other
  have := h.bounds
  have := A.space.facts
  by_cases order : i<x
  · have := other.apart h.out A.syntax_ok (by omega)
    omega
  · have := h.out.apart other A.syntax_ok (by omega)
    omega

theorem broken : Tape.broken T R s A.text (lastGap R F x j) := by
  have clean : Clean A.observed (lastGap R F x j-100*s.R) (lastGap R F x j) F.q :=
    h.clean.congr (fun _ lo hi => (h.same lo (Nat.le_of_lt hi)).symm)
  have := h.bounds
  have := A.space.facts
  have := h.valid.small
  have := A.space.align
  refine ⟨?_,⟨⟨by omega,F.q,h.valid.positive,by omega,clean.period,?_⟩,clean.unmarked⟩⟩
  · by_cases le : lastGap R F x j ≤ (letters A.text).length
    · exact le
    exact (signal_end (show (letters A.text).length ≤ lastGap R F x j-1 by omega)
      (clean.unmarked _ (by omega) (by omega))).elim
  · change A.observed _ ≠ A.observed _
    rw [h.same (by omega) (by omega),h.same (by omega) (by omega)]
    exact h.failure

theorem ordinary (phase : OffsetCovariant R) :
    ordinaryOffset R A.observed (lastGap R F x j) (100*s.R)=F.hi-F.stop R := by
  have := h.valid.inner (Nat.le_refl _)
  have := h.bounds
  have := A.space.facts
  apply ordinary_actual phase h.valid.small h.valid.support.primitive (z:=F.hi) (by omega)
    (by rw [show (F.hi:Int)-((F.hi-F.stop R:Nat):Int)=(F.stop R:Int) by omega]
        exact h.valid.aligned (F.aligned_stop R)) (by omega)
  intro i hi
  rw [h.same (by omega) (by omega),h.actual _ (by omega) (by omega)]
  dsimp only
  congr 1
  omega

end NaturalEnd
end
end GSH.Mixed.Geom
