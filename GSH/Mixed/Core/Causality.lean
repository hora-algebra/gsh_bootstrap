module

public import GSH.Mixed.Core.Instant
public import GSH.Mixed.Core.Veto

@[expose] public section

/-!
Arbitrary histories. A scan asks the local payment question at each
site, including any earlier potential shortening. A completed true
word is allowed to determine the interrogations. The point is that
where the disclosed readings are already identical in two
continuations, all instantaneous outcomes agree. Pending questions
do not have to have the same answers yet.
-/
set_option autoImplicit false
namespace GSH.Pay
variable {I α S : Type}

namespace Board
variable (D : Board I α S) (L : Limits) (A : Tape α)

/-- First nonempty answer in the half-open range [a,a+n). -/
noncomputable def scan (a : Nat) : Nat → Option (I × Answer α S)
  | 0 => none
  | n+1 =>
    match first L A (D.focus a).queue with
    | none => scan (a+1) n
    | some x => some x

theorem stop_at {i : I} {r : Answer α S}
    (winner : first L A D.queue = some (i,r)) {a n : Nat}
    (low : a ≤ D.E.hits i) (high : D.E.hits i < a+n) :
    D.scan L A a n = some (i,r) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [scan]
    by_cases reached : a = D.E.hits i
    · rw [reached,D.actual_site winner]
    · rw [D.no_earlier winner (by omega : a < D.E.hits i)]
      exact ih (by omega) (by omega)

theorem empty (absent : first L A D.queue = none) (a n : Nat) :
    D.scan L A a n = none := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [scan,D.absent absent]
    exact ih _

/-- Include the seal when present. No requirement that any computed
payment hit an ordinary default step. -/
theorem scan_all : D.scan L A 0 (D.E.stop+1) = first L A D.queue := by
  cases hit : first L A D.queue with
  | none => exact D.empty L A hit _ _
  | some p =>
    obtain ⟨i,r⟩ := p
    have end' := (D.won hit).1.inSegment
    exact D.stop_at L A hit (by omega) (by omega)
end Board

/-- A scan can be driven by the current state and site, on a fixed
completed word. State can include the actual history so far, even if
one has not yet proved finiteness of the memory used to drive the
next interrogation. Outputs at a true hard seal can use its own
separate deterministic step, with the full closing record known. -/
structure Driver (I α S : Type) where
  initial : S
  board : S → Nat → Board I α S
  cache : S → Nat → Tape α
  store : S → Nat → Option (I × Answer α S) → S

namespace Driver
variable (L : Limits) (R : Driver I α S)

noncomputable def atSite (x : S) (t : Nat) :=
  first L (R.cache x t) ((R.board x t).focus t).queue

noncomputable def through : Nat → S
  | 0 => R.initial
  | t+1 => R.store (through t) t (R.atSite L (through t) t)

structure Verified (n : Nat) (states : Nat → S) (answers : Nat → Option (I × Answer α S)) : Prop where
  start : states 0 = R.initial
  response : ∀ t, t < n → answers t = R.atSite L (states t) t
  next : ∀ t, t < n → states (t+1) = R.store (states t) t (answers t)

variable {R L}

theorem Verified.correct {n : Nat} {states : Nat → S}
    {answers : Nat → Option (I × Answer α S)} (w : R.Verified L n states answers) :
    (∀ t, t ≤ n → states t = R.through L t) ∧
    (∀ t, t < n → answers t = R.atSite L (R.through L t) t) := by
  have unique : ∀ t, t ≤ n → states t = R.through L t := by
    intro t h
    induction t with
    | zero => exact w.start
    | succ t ih =>
      rw [w.next t h,w.response _ h,ih (by omega),through]
  exact ⟨unique,fun t h => by rw [w.response t h,unique t (by omega)]⟩

/-- Hypotheses are required only along the current public history.
They need not hold on invented states. The exact case is for a closed
record (including a hard seal). In the ordinary case the board may
differ on its entire future. -/
structure Prefix (L : Limits) (R U : Driver I α S) (n lag : Nat) : Prop where
  start : R.initial = U.initial
  records : ∀ t, t < n → ∀ x, x = R.through L t →
    SharedSite L (R.board x t) (U.board x t) (R.cache x t) (U.cache x t) t lag ∨
    R.board x t = U.board x t ∧ R.cache x t = U.cache x t
  append : ∀ t, t < n → ∀ x, x = R.through L t → ∀ response,
    R.store x t response = U.store x t response

namespace Prefix
variable {U : Driver I α S} {n lag : Nat} (p : Prefix L R U n lag)
include p

theorem local_test {t : Nat} (h : t < n) :
    R.atSite L (R.through L t) t = U.atSite L (R.through L t) t := by
  unfold atSite
  rcases p.records t h _ rfl with partialView|⟨x,y⟩
  · exact partialView.decision
  · rw [x,y]

theorem cumulative {t : Nat} (h : t ≤ n) : R.through L t = U.through L t := by
  induction t with
  | zero => exact p.start
  | succ t ih =>
    rw [through,through,p.local_test h,p.append _ h _ rfl,ih (by omega)]

theorem instantaneous {t : Nat} (h : t < n) :
    R.atSite L (R.through L t) t = U.atSite L (U.through L t) t := by
  rw [p.local_test h,p.cumulative (Nat.le_of_lt h)]
end Prefix
end Driver
end GSH.Pay

namespace GSH.Control.Book
variable {I : Type} {B C : Book I} {e p a : Nat}

/-- a is the event address of a payment question, p its integer
visit time. The effective countdown ref is the reference as a visit
ordinal, regardless of whether sufficient orbit actually remains. -/
structure Prefix (B C : Book I) (e p a : Nat) : Prop where
  limit : B.limit = C.limit
  same : ∀ t, t ≤ p → B.pre t = C.pre t
  site : (B.E e).block a ≤ p ∧ p ≤ (B.E e).block a+1
  slack : (B.E e).K ≤ B.limit.lag
  records : (B.E e).Disclosed (C.E e) a B.limit.lag
  ordinary : ∀ i, (B.E e).beginAt i < a → (B.E e).loaded a B.limit.lag i →
    (B.E e).terminal i = (C.E e).terminal i ∧ B.ref e i = C.ref e i

namespace Prefix
variable (u : Prefix B C e p a)
include u

theorem flip : Prefix C B e p a := by
  refine ⟨u.limit.symm,fun t h => (u.same t h).symm,
    (by rw [←u.records.current]; exact u.site),?_,?_,?_⟩
  · rw [←u.records.scale,←u.limit]; exact u.slack
  · rw [←u.limit]; exact u.records.flip
  · intro i prior loaded
    obtain ⟨bi,si,ri⟩ := u.records.openKey i (Or.inr prior)
    have h : (B.E e).loaded a B.limit.lag i := by
      unfold Episode.loaded; rw [si,ri,u.limit,u.records.current]; exact loaded
    obtain ⟨term,ref⟩ := u.ordinary i (by omega) h
    exact ⟨term.symm,ref.symm⟩

theorem charge_forward {i : I} (atP : B.Charge e i p) : C.Charge e i p := by
  have slack := u.slack
  have margin := B.limit.slack
  have stamp := u.site
  have positive := B.limit.lag_pos
  have eligible := atP.early
  have active : (B.E e).beginAt i < a := (B.E e).by_event (by omega)
  have mature : (B.E e).matureBy a B.limit.lag i := Or.inr (by omega)
  obtain ⟨_,si,_⟩ := u.records.openKey _ (Or.inl active)
  obtain ⟨term,ref⟩ := u.ordinary _ active ((B.E e).loadedBy mature)
  refine ⟨(u.same p (by omega)).symm.trans atP.actual,?_,?_,?_,?_,?_⟩
  · intro t l r
    rw [←u.same _ r]
    exact atP.current _ (by omega) r
  · rw [←u.limit,←si]; exact eligible
  · rw [←u.limit,←ref]; exact atP.ahead
  · rw [←u.limit,←ref]; exact atP.behind
  · rw [←u.limit]
    exact u.records.survives (by omega) active mature
      (term.symm.trans atP.survival.ordinary) atP.survival

theorem charge (i : I) : B.Charge e i p ↔ C.Charge e i p :=
  ⟨u.charge_forward,u.flip.charge_forward⟩
end Prefix

/-- Even the deliberate over-exclusion used by Opportunity.lean can
be evaluated from the old exposed portions alone. -/
theorem veto_prefix (bound : B.limit = C.limit)
    (records : ∀ t, t ≤ p → p ≤ t+B.limit.a → ∃ a, Prefix B C (B.pre t) t a) :
    B.Lost p ↔ C.Lost p := by
  constructor
  · rintro ⟨e,i,t,x,h,l⟩
    obtain ⟨a,z⟩ := records t h l
    rw [x.actual] at z
    exact ⟨e,i,t,(z.charge i).mp x,h,by rw [←bound]; exact l⟩
  · rintro ⟨e,i,t,x,h,l⟩
    rw [←bound] at l
    obtain ⟨a,z⟩ := records t h l
    rw [(z.same t (Nat.le_refl _)).trans x.actual] at z
    exact ⟨e,i,t,(z.charge i).mpr x,h,l⟩
end GSH.Control.Book
