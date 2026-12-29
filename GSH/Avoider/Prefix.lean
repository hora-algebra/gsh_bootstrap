module

public import GSH.Avoider.Run

@[expose] public section

/-!
Expansion by prefix tests. First checks earlier applications only
when their proposed endpoint is no later than the paid endpoint.
These tests transport across truncation of the chart. On a valid
chart they exclude *all* earlier successes by the C/T conflict.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} (C : Chart d M V)
  (T : Action α M V) {P Q F S U B : Probe V} {a b n m q t : Nat}

def vacant (P : Probe V) (n : Nat) :=
  ∀ a, a<n → ∀ q, ¬C.jump (C.walk T P a) q

def clean (P : Probe V) (n : Nat) :=
  ∀ a, a<n → ∀ q, q≤(C.walk T P n).pos → ¬C.jump (C.walk T P a) q

def opens (P : Probe V) (n q : Nat) :=
  C.jump (C.walk T P n) q ∧
    ∀ a, a<n → ∀ t, t≤q → ¬C.jump (C.walk T P a) t

inductive Reset (C : Chart d M V) (T : Action α M V) : Probe V → Probe V → Prop
  | home (P : Probe V) : Reset C T P P
  | take {P : Probe V} {n q : Nat} {F : Probe V} : C.opens T P n q →
      Reset C T (C.pay T (C.walk T P n) q) F → Reset C T P F

structure Track (S B : Probe V) (n : Nat) : Prop where
  start : C.Reset T S B
  openEnd : C.clean T B n

structure Genuine (S B : Probe V) (n : Nat) : Prop where
  start : C.Reset T S B
  openEnd : C.vacant T B n

def crossing (B : Probe V) (n q : Nat) :=
  ∃ a, a<n ∧ (C.walk T B n).pos<q ∧ C.jump (C.walk T B a) q

theorem beginTrack (P : Probe V) : C.Genuine T P P 0 :=
  ⟨.home _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

variable {C T}
theorem Reset.trans (a : C.Reset T S B) (b : C.Reset T B F) : C.Reset T S F := by
  induction a with
  | home => exact b
  | take h _ ih => exact .take h (ih b)

theorem Genuine.track (g : C.Genuine T S B n) : C.Track T S B n :=
  ⟨g.start,fun i lt q _ => g.openEnd i lt q⟩

theorem Genuine.opener (g : C.Genuine T S B n) (jump : C.jump (C.walk T B n) q) :
    C.opens T B n q := ⟨jump,fun i lt t _ => g.openEnd i lt t⟩

theorem Genuine.leap (g : C.Genuine T S B n) :
    ∃ U m, C.Genuine T S U m ∧ C.walk T U m=C.leap T (C.walk T B n) := by
  rcases C.alternatives T (C.walk T B n) with ⟨q,h,eq⟩|⟨no,eq⟩
  · refine ⟨C.pay T (C.walk T B n) q,0,⟨?_,?_⟩,eq.symm⟩
    · exact g.start.trans (.take (g.opener h) (.home _))
    · intro a lt; omega
  refine ⟨B,n+1,⟨g.start,?_⟩,eq.symm⟩
  intro a lt
  rcases Nat.lt_or_eq_of_le (show a≤n by omega) with h|rfl
  · exact g.openEnd a h
  exact no

namespace Valid
variable (ok : C.Valid)
include ok

theorem vacant_open (site : C.site P.pos) (h : C.opens T P n q) : C.vacant T P n := by
  intro a lt t old
  have := ok.no_competition T site old lt h.1.1
  have := (ok.jumping (ok.walk_site T site n) h.1).2.2.2.1
  exact h.2 _ lt _ (by omega) old

theorem unique_open (site : C.site P.pos) (x : C.opens T P n q) (y : C.opens T P m t) :
    n=m ∧ q=t := by
  rcases Nat.lt_trichotomy n m with h|rfl|h
  · exact False.elim (ok.vacant_open site y _ h _ x.1)
  · exact ⟨rfl,C.only x.1 y.1⟩
  exact False.elim (ok.vacant_open site x _ h _ y.1)

theorem payment (site : C.site P.pos) (h : C.opens T P n q) :
    C.Reach T P (C.pay T (C.walk T P n) q) :=
  (C.walkReach T (ok.vacant_open site h)).trans (C.jumpReach T h.1)

theorem restarted (site : C.site S.pos) (h : C.Reset T S B) :
    C.Reach T S B := by
  induction h with
  | home => exact .same _
  | take p _ ih =>
    have reached := ok.payment site p
    exact reached.trans (ih (ok.reached_site site reached))

theorem base (site : C.site S.pos) (h : C.Reset T S B) : C.site B.pos :=
  ok.reached_site site (ok.restarted site h)

theorem paidPast (site : C.site P.pos) (h : C.opens T P n q)
    (tail : C.Reset T (C.pay T (C.walk T P n) q) F) :
    P.pos≤(C.walk T P n).pos ∧ (C.walk T P n).pos<q ∧ q≤F.pos := by
  have := ok.walking T site n
  have := (ok.jumping (ok.walk_site T site n) h.1).2.2.2.1
  have := d.scale
  exact ⟨by omega,by omega,ok.ordered_reach (ok.base site (.take h (.home _)))
    (ok.restarted (ok.base site (.take h (.home _))) tail)⟩

theorem tracked (site : C.site S.pos) (h : C.Track T S B n) :
    C.site (C.walk T B n).pos :=
  ok.walk_site T (ok.base site h.start) _

theorem index_of (site : C.site P.pos) (order : (C.walk T P a).pos≤(C.walk T P b).pos) :
    a≤b := by
  apply Nat.le_of_not_gt
  intro bad
  have := ok.walk_strict T site bad
  omega

/-- A reset at or before the end of an expanded default segment
cannot lie strictly inside that segment. -/
theorem same_segment (site : C.site S.pos) (h : C.Track T S B n)
    (later : C.Reset T S U) (between : B.pos≤U.pos) (limit : U.pos≤(C.walk T B n).pos) :
    B=U := by
  obtain ⟨start,clean⟩ := h
  induction start generalizing U with
  | @home P =>
    cases later with
    | home => rfl
    | @take _ m q F step tail =>
      have := ok.paidPast site step tail
      have lt : m<n := by
        have := ok.index_of (T:=T) (a:=m) (b:=n) site (by omega)
        by_cases eq : m=n
        · subst m; omega
        omega
      exact False.elim (clean _ lt _ (by omega) step.1)
  | @take P i q F step tail ih =>
    have current := ok.paidPast site step tail
    cases later with
    | home => omega
    | take other fresh =>
      obtain ⟨rfl,rfl⟩ := ok.unique_open site step other
      exact ih (ok.reached_site site (ok.payment site step)) fresh between limit clean

theorem reaches_walk (site : C.site S.pos) (h : C.Genuine T S B n) :
    C.Reach T S (C.walk T B n) :=
  (ok.restarted site h.start).trans (C.walkReach T h.openEnd)

theorem no_cross (site : C.site S.pos) (h : C.Track T S B n)
    (none : ∀ q, ¬C.crossing T B n q) :
    C.Reach T S (C.walk T B n) := by
  apply ok.reaches_walk site
  refine ⟨h.start,?_⟩
  intro a lt q hit
  have later : (C.walk T B n).pos<q :=
    Nat.lt_of_not_le fun early => h.openEnd _ lt _ early hit
  exact none _ ⟨a,lt,later,hit⟩

theorem gate_real (site : C.site S.pos) (h : C.Track T S B n)
    (gate : C.gate (C.walk T B n)) : C.Reach T S (C.walk T B n) := by
  apply ok.no_cross site h
  rintro q ⟨a,lt,early,hit⟩
  exact ok.conflict T (ok.base site h.start) hit lt early gate

theorem crossing_open (site : C.site S.pos) (h : C.Track T S B n)
    (lt : a<n) (hit : C.jump (C.walk T B a) q) :
    C.opens T B a q := by
  refine ⟨hit,?_⟩
  intro b blt t _ old
  have orig := ok.base site h.start
  have := ok.no_competition T orig old blt hit.1
  have := ok.walk_strict T orig lt
  exact h.openEnd _ (by omega) _ (by omega) old

theorem across (site : C.site S.pos) (h : C.Track T S B n)
    (lt : a<n) (hit : C.jump (C.walk T B a) q)
    (after : (C.walk T B n).pos<Q.pos) :
    C.Reach T S Q ↔ C.Reach T (C.pay T (C.walk T B a) q) Q := by
  have orig := ok.base site h.start
  have ready := (ok.restarted site h.start).trans (C.walkReach T
    (ok.vacant_open orig (ok.crossing_open site h lt hit)))
  constructor
  · intro path
    rw [←C.paid T hit]
    exact ok.nextReach site ready path (Nat.lt_trans (ok.walk_strict T orig lt) after)
  exact fun tail => ready.trans ((C.jumpReach T hit).trans tail)

theorem onward (site : C.site S.pos) (h : C.Track T S B n)
    (none : ∀ q, ¬C.crossing T B n q) (after : (C.walk T B n).pos≤Q.pos) :
    C.Reach T S Q ↔ C.Reach T (C.walk T B n) Q :=
  ⟨fun path => ok.suffix site (ok.no_cross site h none) path after,
    fun tail => (ok.no_cross site h none).trans tail⟩
end Valid
end
end GSH.Avoider.Chart
