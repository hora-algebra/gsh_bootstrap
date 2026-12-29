module

public import GSH.Mixed.Activation

@[expose] public section

/-!
Free checkpoints, including those strictly inside a segment
without a preceding payment. The criterion for a dropped application
is local to its own lifetime. It need not name the eventual winner.
-/
set_option autoImplicit false
namespace GSH.Pay.Board
open GSH.Control
open scoped Classical
noncomputable section

variable {I K S : Type} {D F : Board I K S}
  {L : Limits} {A B : Tape K} {i j : I} {a b : Answer K S}
  {t : Nat} {keep : I → Prop}

def Usable (D : Board I K S) (i : I) := i ∈ D.keys ∧ D.valid i ∧ D.E.Wins i

theorem Ready.usable (r : D.Ready L A i a) : D.Usable i :=
  ⟨r.member,r.valid,r.tests⟩

/-- A certificate through a short horizon. A dropped old candidate,
if it were able to pay on the unaltered trajectory, would have an
earlier intervention in its lifetime. -/
def Cleared (D : Board I K S) (L : Limits) (A : Tape K) (keep : I → Prop) :=
  ∀ i a, ¬keep i → D.Ready L A i a →
    ∃ j b, D.Ready L A j b ∧ D.E.hits j<D.E.hits i

theorem Cleared.actual (h : D.Cleared L A keep) (hit : first L A D.queue=some (i,a)) :
    keep i := by
  apply Classical.byContradiction
  intro no
  obtain ⟨j,b,r,early⟩ := h i a no (ready hit)
  have clash := D.no_earlier hit early
  rw [r.here] at clash
  contradiction

structure Projected (D F : Board I K S) (L : Limits) (A B : Tape K)
    (keep : I → Prop) : Prop where
  old : D.Cleared L A keep
  factual : ∀ i, F.Usable i ↔ keep i ∧ D.Usable i
  order : ∀ i j, F.Usable i → F.Usable j →
    F.E.hits i<F.E.hits j → D.E.hits i<D.E.hits j
  reads : ∀ i, F.Usable i → (D.action i).run L A=(F.action i).run L B

namespace Projected
variable (h : D.Projected F L A B keep)
include h

theorem reflect (received : F.Ready L B i a) : D.Ready L A i a := by
  have old := ((h.factual i).mp received.usable).2
  exact ⟨old.1,old.2.1,old.2.2,(h.reads i received.usable).trans received.actual⟩

theorem equal : first L A D.queue=first L B F.queue := by
  cases p : first L A D.queue with
  | none =>
    cases e : first L B F.queue with
    | none => rfl
    | some pair =>
      obtain ⟨j,a⟩ := pair
      have ok := h.reflect (ready e)
      have absent := D.absent p (D.E.hits j)
      rw [ok.here] at absent
      contradiction
  | some pair =>
    obtain ⟨i,b⟩ := pair
    have chosen := ready p
    have fresh := (h.factual i).mpr ⟨h.old.actual p,chosen.usable⟩
    have received : F.Ready L B i b := ⟨fresh.1,fresh.2.1,fresh.2.2,
      (h.reads _ fresh).symm.trans chosen.actual⟩
    symm
    apply received.first_of
    intro j a r early
    have void := D.no_earlier p (h.order _ _ r.usable fresh early)
    rw [(h.reflect r).here] at void
    contradiction

end Projected

/-- The names of fresh ordinary proposals may be chosen relative
to the common suffix. Their eligibility tests must still include
the earlier opposing columns, even for a dropped proposal. -/
structure Free (D F : Board I K S) (L : Limits) (A B : Tape K)
    (keep : I → Prop) (t : Nat) : Prop where
  old : D.Cleared L A keep
  factual : ∀ i, F.Usable i ↔ keep i ∧ D.Usable i
  order : ∀ i j, F.Usable i → F.Usable j → F.E.hits i<F.E.hits j → D.E.hits i<D.E.hits j
  span : ∀ i, F.Usable i → (D.action i).span=t+(F.action i).span
  later : ∀ i, F.Usable i →
    0<(F.action i).span ∨ (F.action i).command.mode=.terminalV
  recent : ∀ i, F.Usable i → ∀ n, n < (F.action i).span →
    n < (F.action i).command.mode.width L → (D.action i).newer n=(F.action i).newer n
  command : ∀ i, F.Usable i → (D.action i).command=(F.action i).command
  fresh : ∀ i, F.Usable i → (F.action i).Fresh L

namespace Free
variable (h : D.Free F L A B keep t)
include h

theorem outcome (used : F.Usable i) : (D.action i).run L A=(F.action i).run L B := by
  have share : Offer.Aperture L A B (D.action i) (F.action i) t 0 :=
    ⟨h.span i used,h.later i used,congrArg _ (h.command i used),h.recent i used,
      fun n small => False.elim (Nat.not_lt_zero _ small),
      (h.fresh i used).noCache (h.later i used)⟩
  exact share.fixed (h.command i used)

theorem toProjected : D.Projected F L A B keep :=
  ⟨h.old,h.factual,h.order,fun _ used => h.outcome used⟩

theorem equal : first L A D.queue=first L B F.queue := h.toProjected.equal

end Free
end
end GSH.Pay.Board
