module

public import GSH.Mixed.Activation

@[expose] public section

/-!
An opposed hard or a coupled closing hard. The proof needs
the column at the earlier opening even for a still unsettled
unlike pair. It does not require any later statement by the
older terminal after this opening.
-/
set_option autoImplicit false
namespace GSH.Pay.Board
open GSH.Control GSH.Forecast
open scoped Classical
noncomputable section

variable {I K S X : Type} {D : Board I K S}
  {L : Limits} {A : Tape K} {i j : I} {a : Answer K S}

namespace Profile
variable (p : D.Profile X)

/-- A pending low position opposing all earlier effective rows.
The other candidates must be high once the hard opens. In a
coupled span the second low position is a finish at the closing
hard and produces no new candidate. -/
structure Hard (i : I) : Prop where
  role : D.E.role i=.slot
  earlier : D.E.CheckPast p.signs p.fields i
  closing : D.E.block D.E.stop ≤ D.E.start i+D.E.T
  last : ∀ j, j ∈ D.keys → D.valid j → D.E.role j=.slot →
    D.E.beginAt j<D.E.beginAt i

variable {p}
namespace Hard
variable (h : p.Hard i)
include h

theorem mustBeNear (w : D.E.Wins j) (early : D.E.beginAt j<D.E.beginAt i)
    (pending : D.E.beginAt i<D.E.hits j) : D.E.near j i := by
  by_cases near : D.E.near j i
  · exact near
  have ordered := D.E.orient early near
  have predict := w.tests i ordered pending near (by
    intro skipOne
    have := skipOne.1
    rw [h.role] at this
    contradiction)
  exact False.elim (D.E.opposed predict (p.reads.past.mp h.earlier j ordered near))

theorem immature (w : D.E.Wins j)
    (high : D.E.role j=.visit)
    (close : D.E.start i ≤ D.E.start j+D.E.K) : False := by
  have cut : D.E.hit j ≤ D.E.block D.E.stop := D.E.monotone w.inSegment
  have := h.closing
  have := w.mature high
  have := D.E.large
  omega

theorem opposed (r : D.Ready L A j a) (pending : D.E.beginAt i<D.E.hits j) :
    False := by
  by_cases early : D.E.beginAt j<D.E.beginAt i
  · rcases h.mustBeNear r.tests early pending with left|right
    · exact h.immature r.tests left.1 left.2.2.1
    · have role := right.1
      rw [h.role] at role
      contradiction
  have high : D.E.role j=.visit := by
    cases role : D.E.role j with
    | visit => rfl
    | slot => exact False.elim (early (h.last j r.member r.valid role))
    | old =>
      by_cases same : D.E.beginAt j=D.E.beginAt i
      · have := D.E.distinct same
        subst j
        rw [h.role] at role
        contradiction
      · exact False.elim (D.E.first (show D.E.beginAt i<D.E.beginAt j by omega) role)
  have le : D.E.start i ≤ D.E.start j := D.E.monotone (by omega)
  exact h.immature r.tests high (by omega)

theorem forces (q : D.Quiet L A (D.E.beginAt i)) : first L A D.queue=none := by
  cases win : first L A D.queue with
  | none => rfl
  | some pair =>
    obtain ⟨j,a⟩ := pair
    have r := ready win
    exact False.elim (h.opposed r (q.before r))

end Hard
end Profile

/-- On a discharged short span there is no older owner, and no
intervening low. This also applies with no fresh visits. -/
theorem short_span (high : ∀ i, i ∈ D.keys → D.valid i → D.E.role i=.visit)
    (short : ∀ i, i ∈ D.keys → D.valid i → D.E.block D.E.stop < D.E.start i+D.E.H) :
    first L A D.queue=none := by
  cases win : first L A D.queue with
  | none => rfl
  | some pair =>
    obtain ⟨j,a⟩ := pair
    have w := ready win
    have cut : D.E.hit j ≤ D.E.block D.E.stop := D.E.monotone w.tests.inSegment
    have := w.tests.mature (high _ w.member w.valid)
    have := short _ w.member w.valid
    omega

end
end GSH.Pay.Board
