module

public import GSH.Mixed.Free

@[expose] public section

/-!
Recreating a paying issue at a proposed arrival. The new issue
can have another name, its own installation permissions, and an
abbreviated duration. Any true paid command must retain its cache
effect, possibly by suppressing a failed optional installation.
-/
set_option autoImplicit false
namespace GSH.Pay.Board
open GSH.Control
open scoped Classical
noncomputable section

variable {I K S : Type} {D F : Board I K S} {L : Limits}
  {A B : Tape K} {i j : I} {a : Answer K S} {t w : Nat}

structure Recall (D F : Board I K S) (L : Limits)
    (A B : Tape K) (i j : I) (t w : Nat) : Prop where
  future : Nonempty (D.E.Suffix F.E i j)
  old : F.E.role j=.old
  listed : j ∈ F.keys
  eligible : F.valid j
  early : F.E.finish j < F.E.hits j
  ending : F.E.hits j ≤ F.E.stop
  duration : F.E.terminal j →
    F.E.block F.E.stop - F.E.start j ≤ D.E.block D.E.stop - D.E.start i ∧ D.E.T ≤ F.E.T
  cache : Offer.Aperture L A B (D.action i) (F.action j) t w
  child : Receipt.Equivalent L (D.action i).command (F.action j).command
    ((F.action j).incoming L B)

theorem Recall.pay (h : D.Recall F L A B i j t w)
    (paid : D.Ready L A i a) : first L B F.queue=some (j,a) := by
  obtain ⟨suffix⟩ := h.future
  have firstPay := D.E.resumes F.E paid.tests suffix h.old h.early h.ending h.duration
  exact F.paid firstPay h.listed h.eligible ((h.cache.run h.child).symm.trans paid.actual)

/-- Stated solely in terms of local questions on or before the
desired payment. This includes the case of an actually paying
installation at the original checkpoint. -/
structure Witness (D : Board I K S) (L : Limits)
    (A : Tape K) (i : I) (a : Answer K S) : Prop where
  here : D.Ready L A i a
  earlier : ∀ t, t < D.E.hits i → first L A (D.focus t).queue=none

theorem Witness.actual (h : D.Witness L A i a) : first L A D.queue=some (i,a) := by
  apply h.here.first_of
  intro j b r early
  have eq := h.earlier _ early
  rw [r.here] at eq
  contradiction

theorem witness (hit : first L A D.queue=some (i,a)) : D.Witness L A i a :=
  ⟨ready hit,fun _ early => D.no_earlier hit early⟩

end
end GSH.Pay.Board
