module

public import GSH.Mixed.Core.Orders

@[expose] public section

/-!
The closing hard and the protected gap of a genuine unlike pair.
An immediate hard operation makes no delayed request of its own.
The theorem assumes just past avoidance on the actual slot. In
particular there is no demand that the hard have passed a weak
ordinary test or have a usable post before the stop.
-/
set_option autoImplicit false
namespace GSH.Control.Episode
variable {I : Type} (E : Episode I)

/-- No opportunity intervenes while the second slot of an unlike
pair, or the output of a closing hard, is awaited. Applying a bound
to the first possible intervention on an uninterrupted episode
suffices. The earlier payment can be a terminal or an installation.
Only C, not the weak predicate, occurs here. -/
theorem gap_clear {i j : I}
    (slot : E.role i = .slot)
    (past : ∀ x, E.finish x < E.beginAt i → ¬E.near x i → E.past i x)
    (soon : E.last i + E.K < E.start i + E.H)
    (w : E.Wins j) (after : E.beginAt i < E.hits j)
    (early : E.hits j ≤ E.finish i) : False := by
  have byEnd : E.hit j ≤ E.last i := E.monotone early
  have high : E.role j = .visit → E.start j + E.K < E.start i := by
    intro visit
    have := w.mature visit
    omega
  have remote : ¬ E.near j i := by
    rintro (⟨v,_,e,_⟩|⟨v,_,_,_⟩)
    · have := high v; omega
    · rw [slot] at v; contradiction
  by_cases earlier : E.beginAt j < E.beginAt i
  · have retired := E.orient earlier remote
    have visible : ¬ E.skip j i := by
      intro bad
      have := bad.1
      rw [slot] at this; contradiction
    have saw := w.tests _ retired after remote visible
    exact E.opposed saw (past _ retired remote)
  by_cases equal : E.beginAt j = E.beginAt i
  · have active := w.active
    rw [E.distinct equal] at active early
    omega
  have future : E.beginAt i < E.beginAt j := by omega
  cases role : E.role j with
  | old => exact E.first future role
  | visit =>
    have := high role
    have le : E.start i ≤ E.start j := E.monotone (Nat.le_of_lt future)
    omega
  | slot =>
    have before := E.pairwise future slot role
    have ordered := E.ordered j
    have live := w.active
    omega

/-- A short closing hard with U, or with an unmatched V, or with
an earlier mated U. Use its closing output for the finish of this
non-ordinary entry; any earlier terminal would need its opening. -/
theorem hard_clear {i : I} (slot : E.role i = .slot)
    (past : ∀ x, E.finish x < E.beginAt i → ¬E.near x i → E.past i x)
    (endAt : E.finish i = E.stop) (length : E.block E.stop ≤ E.start i + E.T) :
    ∀ j, E.Wins j → E.beginAt i < E.hits j → False := by
  intro j w after
  have span : E.last i ≤ E.start i + E.T := by unfold last; rwa [endAt]
  have end' := w.inSegment
  have := E.large
  exact E.gap_clear slot past (by omega) w after (by omega)

/-- After a hard with only U, old forecasts and applicants have
been removed. On the initial pair span only a fresh high can
attempt to interleave, and cannot yet have matured. -/
theorem after_discharge {i : I} (slot : E.role i = .slot)
    (initial : ∀ j, E.beginAt i ≤ E.beginAt j)
    (soon : E.last i + E.K < E.start i + E.H) :
    ∀ j, E.Wins j → E.hits j ≤ E.finish i → False := by
  intro j w pay
  have active := w.active
  have begin := initial j
  have order := E.ordered j
  apply E.gap_clear slot _ soon w (by omega) pay
  intro x e _
  have := E.ordered x
  have := initial x
  omega

end GSH.Control.Episode
