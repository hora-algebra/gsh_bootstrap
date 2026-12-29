module

public import Std

@[expose] public section

/-!
Opposition within one fixed episode, Sections 19.3–4 and 22.1–2.
The event order separates a payment, any one installation, and fresh
starts at the same letter coordinate. Block numbers can agree. A hit
strictly between ordinary visits has the preceding block; a hit at
the next visit has the next block.
-/
set_option autoImplicit false
namespace GSH.Control

/-- These are launch roles, distinct from the H and V packet types.
In particular a single U opens at a slot even though its target is H. -/
inductive Role where
  | visit
  | slot
  | old
  deriving DecidableEq, Repr

/-- The horizon T bounds time to a terminal in blocks. H is the lower
age at any possible ordinary hit of a fresh high, in the same units.
The platform for this record is one uninterrupted ordinary episode. -/
structure Episode (I : Type) where
  K : Nat
  T : Nat
  H : Nat
  large : T + K < H
  stop : Nat
  block : Nat → Nat
  monotone : ∀ {i j}, i ≤ j → block i ≤ block j
  beginAt : I → Nat
  finish : I → Nat
  role : I → Role
  hits : I → Nat
  general : I → Bool
  terminal : I → Bool
  ordered : ∀ i, beginAt i ≤ finish i
  distinct : ∀ {i j}, beginAt i = beginAt j → i = j
  first : ∀ {i j}, beginAt i < beginAt j → role j ≠ .old
  point : ∀ i, role i ≠ .slot → finish i = beginAt i
  pairwise : ∀ {i j}, beginAt i < beginAt j → role i = .slot → role j = .slot →
      finish i < beginAt j
  weak : I → Prop
  predicts : I → I → Prop
  past : I → I → Prop
  opposed : ∀ {i j}, predicts i j → past j i → False

namespace Episode
variable {I : Type} (E : Episode I)

def start (i : I) := E.block (E.beginAt i)
def last (i : I) := E.block (E.finish i)
def hit (i : I) := E.block (E.hits i)

/-- v is the visit and l the low. This formula includes a visit
between the two slots of unlike mates. -/
def adjacent (v l : I) : Prop :=
    E.role v = .visit ∧ E.role l = .slot ∧
    E.start l ≤ E.start v + E.K ∧ E.start v ≤ E.last l + E.K

def near (i j : I) : Prop := E.adjacent i j ∨ E.adjacent j i

theorem orient {i j : I} (early : E.beginAt i < E.beginAt j)
    (far : ¬ E.near i j) : E.finish i < E.beginAt j := by
  by_cases slot : E.role i = .slot
  · cases h : E.role j with
    | old => exact False.elim (E.first early h)
    | slot => exact E.pairwise early slot h
    | visit =>
      by_cases after : E.finish i < E.beginAt j
      · exact after
      have a : E.start i ≤ E.start j := E.monotone (Nat.le_of_lt early)
      have b : E.start j ≤ E.last i := E.monotone (Nat.le_of_not_gt after)
      exact False.elim (far (Or.inr ⟨h,slot,by omega,by omega⟩))
  · rw [E.point i slot]; exact early

/-- All fresh permissions, with the actual common weak value. A row
of an installation is used unconditionally. -/
structure Allowed (i : I) : Prop where
  earlier : ∀ j, E.finish j < E.beginAt i → ¬E.near j i → E.past i j
  low : E.role i = .slot → E.terminal i = false → E.weak i
  high : ∀ j, E.adjacent i j → ¬E.weak j

/-- Eligibility of a candidate hit on the uninterrupted trajectory.
No comparison is suppressed by the later candidate's own failure. -/
structure Timely (i : I) : Prop where
  active : E.finish i < E.hits i
  inSegment : E.hits i ≤ E.stop
  mature : E.role i = .visit → E.start i + E.H ≤ E.hit i
  terminalShort : E.terminal i → E.block E.stop ≤ E.start i + E.T

def skip (i j : I) : Prop :=
  E.role j = .visit ∧ (E.terminal i ∨ E.general i ∧ E.hit i = E.start j)

def Tests (i : I) : Prop :=
  ∀ j, E.finish i < E.beginAt j → E.beginAt j < E.hits i →
    ¬E.near i j → ¬E.skip i j → E.predicts i j

structure Wins (i : I) : Prop extends E.Allowed i, E.Timely i where
  tests : E.Tests i

theorem old_comparison {i j : I} (early : E.beginAt i < E.beginAt j)
    (later : E.Allowed j) (far : ¬E.near i j) : ¬E.predicts i j :=
  fun prediction => E.opposed prediction (later.earlier _ (E.orient early far) far)

theorem terminal_omission {i j : I} (a : E.Timely i) (b : E.Timely j)
    (term : E.terminal i) (fresh : E.role j = .visit)
    (nearby : E.start i ≤ E.start j + E.K) : False := by
  have endi := a.terminalShort term
  have soon := b.mature fresh
  have cut : E.hit j ≤ E.block E.stop := E.monotone b.inSegment
  have := E.large
  omega

theorem adjacent_conflict {i j : I} (a : E.Allowed i) (b : E.Allowed j)
    (nonterminal : E.terminal j = false) (near : E.adjacent i j) : False :=
  a.high _ near (b.low near.2.1 nonterminal)

theorem near_impossible {i j : I} (a : E.Wins i) (b : E.Wins j)
    (near : E.adjacent i j) : False := by
  cases t : E.terminal j with
  | false => exact E.adjacent_conflict a.toAllowed b.toAllowed t near
  | true => exact E.terminal_omission b.toTimely a.toTimely t near.1 near.2.2.1

theorem far {i j : I} (a : E.Wins i) (b : E.Wins j) : ¬ E.near i j := by
  rintro (l|r)
  · exact E.near_impossible a b l
  · exact E.near_impossible b a r

/-- The only possible overlap through the later opening: the earlier
owner pays at a general shortening of the later fresh high's block.
The later fresh high itself cannot pay that early. -/
theorem overlap {i j : I} (a : E.Wins i) (b : E.Wins j)
    (early : E.beginAt i < E.beginAt j) (atRisk : E.beginAt j < E.hits i) :
    E.role j = .visit ∧ E.general i ∧ E.hit i = E.start j ∧ E.hits i < E.hits j := by
  have f := E.far a b
  have omitted : E.skip i j := by
    by_cases omitted : E.skip i j
    · exact omitted
    exact False.elim (E.old_comparison early b.toAllowed f
      (a.tests _ (E.orient early f) atRisk f omitted))
  obtain ⟨v,t|⟨gen,e⟩⟩ := omitted
  · have le : E.start i ≤ E.start j := E.monotone (Nat.le_of_lt early)
    exact False.elim (E.terminal_omission a.toTimely b.toTimely t v (by omega))
  · have first := b.mature v
    have := E.large
    refine ⟨v,gen,e,?_⟩
    by_cases bad : E.hits j ≤ E.hits i
    · have last : E.hit j ≤ E.hit i := E.monotone bad
      omega
    · omega

theorem earlier_hit {i j : I} (a : E.Wins i) (b : E.Wins j)
    (early : E.beginAt i < E.beginAt j) : E.hits i < E.hits j := by
  by_cases risk : E.beginAt j < E.hits i
  · exact (E.overlap a b early risk).2.2.2
  · have := b.active
    have := E.ordered j
    omega

theorem unique {i j : I} (a : E.Wins i) (b : E.Wins j)
    (hit : E.hits i = E.hits j) : i = j := by
  by_cases l : E.beginAt i < E.beginAt j
  · have := E.earlier_hit a b l; omega
  by_cases r : E.beginAt j < E.beginAt i
  · have := E.earlier_hit b a r; omega
  exact E.distinct (by omega)


def firstPay (i : I) : Prop :=
  E.Wins i ∧ ∀ j, E.Wins j → E.hits j ≤ E.hits i → j = i

/-- A proposed fresh high may need the physical veto, but only
against an earlier viable payment in the very same block. A physical
low needs no such additional condition. -/
theorem forced {i : I} (a : E.Wins i)
    (safe : E.role i = .visit → ∀ j, E.Wins j →
      E.beginAt j < E.beginAt i → E.general j → E.hit j = E.start i → False)
    (pending : ∀ j, E.Wins j → E.hits j ≤ E.hits i → E.beginAt i < E.hits j) :
    E.firstPay i := by
  refine ⟨a,?_⟩
  intro j b lt
  by_cases e : E.beginAt j < E.beginAt i
  · obtain ⟨v,g,hit,_⟩ := E.overlap b a e (pending _ b lt)
    exact False.elim (safe v _ b e g hit)
  by_cases later : E.beginAt i < E.beginAt j
  · have := E.earlier_hit a b later
    omega
  exact E.distinct (by omega)

theorem installed {i : I} (a : E.Wins i) (old : E.role i = .old) : E.firstPay i := by
  refine ⟨a,?_⟩
  intro j b lt
  by_cases e : E.beginAt j < E.beginAt i
  · exact False.elim (E.first e old)
  by_cases later : E.beginAt i < E.beginAt j
  · have := E.earlier_hit a b later
    omega
  exact E.distinct (by omega)

/-- Survivor test through completed blocks ending at a past cutoff.
There is no terminal or last incomplete-block omission. -/
structure Survives (i : I) (cut : Nat) : Prop extends E.Allowed i where
  ordinary : E.terminal i = false
  tests : ∀ j, E.finish i < E.beginAt j → E.start j < cut →
    ¬ E.near i j → E.predicts i j

theorem simultaneous {i j : I} {c d : Nat}
    (a : E.Survives i c) (b : E.Survives j d)
    (early : E.beginAt i < E.beginAt j) (mature : E.start j < c) : False := by
  have far : ¬E.near i j := by
    rintro (l|r)
    · exact E.adjacent_conflict a.toAllowed b.toAllowed b.ordinary l
    · exact E.adjacent_conflict b.toAllowed a.toAllowed a.ordinary r
  exact E.old_comparison early b.toAllowed far (a.tests _ (E.orient early far) mature far)

theorem one_survivor {i j : I} {c d : Nat}
    (a : E.Survives i c) (b : E.Survives j d)
    (young_i : E.start i < d) (young_j : E.start j < c) : i = j := by
  by_cases l : E.beginAt i < E.beginAt j
  · exact False.elim (E.simultaneous a b l young_j)
  by_cases r : E.beginAt j < E.beginAt i
  · exact False.elim (E.simultaneous b a r young_i)
  exact E.distinct (by omega)

end Episode
end GSH.Control
