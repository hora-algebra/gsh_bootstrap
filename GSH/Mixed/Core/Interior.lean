import GSH.Mixed.Core.Resize

/-!
An unpaid free checkpoint may be well inside an ordinary episode.
The restored queue does not have the original arrival counts. The
projection proof compares offers with those counts actually reduced.
Tombstoned earlier columns remain in the tests, although their
associated applications cease to be payment candidates.
-/
set_option autoImplicit false
namespace GSH.Pay

variable {I α S : Type}

def Offer.shorten (e : Offer α S) (t : Nat) : Offer α S :=
  {e with span := e.span-t}

/-- No retained fresh launch requires *even* the current age zero
entry on arrival, if the next ordinary payment is strictly later and
a V reaches its own post at or after the checkpoint. -/
theorem Offer.Fresh.noCache {e : Offer α S} {L : Limits} (fresh : e.Fresh L)
    (later : 0 < e.span ∨ e.command.mode = .terminalV) : e.safe L 0 := by
  have scale := L.veryLong
  unfold Offer.Fresh at fresh
  unfold Offer.safe
  cases b : e.command.mode <;> simp only [b, Mode.width] at * <;>
    first | omega | rcases later with x|y <;> first | omega | contradiction

theorem Offer.independent {e : Offer α S} {L : Limits} {t : Nat}
    (elapsed : t ≤ e.span)
    (later : t < e.span ∨ e.command.mode = .terminalV)
    (fresh : (e.shorten t).Fresh L)
    (A B : Tape α) : e.run L A = (e.shorten t).run L B := by
  have live : 0 < (e.shorten t).span ∨ (e.shorten t).command.mode = .terminalV := by
    simp only [shorten]; rcases later with h|h
    · exact Or.inl (by omega)
    · exact Or.inr h
  have ok : Offer.Aperture L A B e (e.shorten t) t 0 :=
    ⟨by simp only [shorten]; omega, live, rfl, fun _ _ _ => rfl, fun _ h => by omega,
      fresh.noCache live⟩
  exact ok.fixed rfl

namespace Board
variable (D : Board I α S)

def omitOld (t : Nat) (keep : I → Bool) : Board I α S :=
  {D with action := fun i => (D.action i).shorten t,
          valid := fun i => D.valid i ∧ keep i}

/-- The projections delete applications only, not the cells and
unconditional predicates they have contributed to E. -/
theorem old_queue (t : Nat) (keep : I → Bool) (xs : List I) :
    (D.omitOld t keep).pending xs =
    (projected keep (D.pending xs)).map (fun p => (p.1,p.2.shorten t)) := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    rw [pending,pending,ih]
    by_cases allowed : D.E.Wins i ∧ D.valid i
    · cases h : keep i <;>
        simp [omitOld,allowed.1,allowed.2,h,projected]
    · have nope : ¬ (D.E.Wins i ∧ D.valid i ∧ keep i) :=
        fun x => allowed ⟨x.1,x.2.1⟩
      simp only [omitOld, if_neg allowed, if_neg nope]

theorem interior {L : Limits} {A B : Tape α} {t : Nat} {keep : I → Bool}
    (survives : ∀ i x, first L A D.queue = some (i,x) → keep i)
    (retained : ∀ i, keep i → D.E.Wins i → D.valid i →
      t ≤ (D.action i).span ∧
      (t < (D.action i).span ∨ (D.action i).command.mode = .terminalV) ∧
      ((D.action i).shorten t).Fresh L) :
    first L A D.queue = first L B (D.omitOld t keep).queue := by
  unfold queue at *
  change first L A (D.pending D.keys) = first L B ((D.omitOld t keep).pending D.keys)
  generalize D.keys = xs at survives ⊢
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    by_cases yes : D.E.Wins i ∧ D.valid i
    · have current : D.pending (i::tail) = (i,D.action i)::D.pending tail :=
        by rw [pending,if_pos yes]
      rw [current] at survives ⊢
      cases kept : keep i with
      | false =>
        have rejected : ¬ ((D.omitOld t keep).E.Wins i ∧ (D.omitOld t keep).valid i) :=
          fun e => Bool.false_ne_true (kept.symm.trans e.2.2)
        rw [pending,if_neg rejected]
        cases ready : (D.action i).run L A with
        | some x =>
          have := survives i x (by simp [first,ready])
          rw [kept] at this; contradiction
        | none =>
          simp only [first,ready] at survives ⊢
          exact ih survives
      | true =>
        have accepted : (D.omitOld t keep).E.Wins i ∧ (D.omitOld t keep).valid i :=
          ⟨yes.1,yes.2,kept⟩
        obtain ⟨elapsed,later,fresh⟩ := retained i kept yes.1 yes.2
        have same := Offer.independent elapsed later fresh A B
        rw [show (D.omitOld t keep).pending (i::tail) =
          (i,(D.action i).shorten t)::(D.omitOld t keep).pending tail from
          by rw [pending,if_pos accepted]; rfl]
        cases ready : (D.action i).run L A with
        | some x => simp [first,←same,ready]
        | none =>
          simp only [first,←same,ready] at survives ⊢
          exact ih survives
    · have no : ¬ ((D.omitOld t keep).E.Wins i ∧ (D.omitOld t keep).valid i) :=
        fun e => yes ⟨e.1,e.2.1⟩
      rw [pending,if_neg yes] at survives ⊢
      rw [pending,if_neg no]
      exact ih survives

end Board

/-- Free interior checkpoint with an arbitrary finite horizon after
it. The old and restored records may even use unrelated prior caches.
All old comparison cells remain on the projected board. -/
theorem free_inside {L : Limits} {C : Program I α S}
    {D : Board I α S} {x y : S} {A B : Tape α} {t : Nat} {keep : I → Bool}
    (original : C.queue x = D.queue) (restored : C.queue y = (D.omitOld t keep).queue)
    (closing : C.exhausted x = C.exhausted y)
    (survives : ∀ i u, first L A D.queue = some (i,u) → keep i)
    (retained : ∀ i, keep i → D.E.Wins i → D.valid i →
      t ≤ (D.action i).span ∧
      (t < (D.action i).span ∨ (D.action i).command.mode = .terminalV) ∧
      ((D.action i).shorten t).Fresh L) (n : Nat) :
    C.run L (n+1) x A = C.run L (n+1) y B := by
  rw [Program.run,Program.run,original,restored,closing,D.interior (B:=B) survives retained]

end GSH.Pay
