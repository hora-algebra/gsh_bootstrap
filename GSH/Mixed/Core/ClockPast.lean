module

public import GSH.Mixed.Core.Key

@[expose] public section

/-!
The successive decisions of Chapter 13.3 through an exposed past.
The word can change arbitrarily after x, including the actual stop.
A later visit may mark a gap with pending zero transitions.
-/
set_option autoImplicit false
namespace GSH.Recall

def Seen (x a b : Nat) : Prop := a=b ∨ x<a ∧ x<b

namespace Seen
variable {x a b c d : Nat} {F G : Nat → Bool} {L R : Nat}
theorem eq (h : Seen x a b) (up : a ≤ x) : a=b := by
  unfold Seen at h; omega

theorem add (h : Seen x a b) (k : Nat) : Seen x (a+k) (b+k) := by
  unfold Seen at *; omega

theorem meet (one : Seen x a b) (two : Seen x c d) : Seen x (min a c) (min b d) := by
  unfold Seen at *; omega

theorem scan (same : ∀ i, i ≤ x → F i = G i) (l : x < L) (r : x < R)
    (start : Seen x a b) : Seen x (first F L a) (first G R b) := by
  have k := search F L a
  have h := search G R b
  have := k.lower
  have := h.lower
  unfold Seen at *
  have w : first F L a ≤ x → first G R b ≤ first F L a := by
    intro d
    exact h.least _ (by omega) (by omega) ((same _ d).symm.trans (k.yes (by omega)))
  have t : first G R b ≤ x → first F L a ≤ first G R b := by
    intro d
    exact k.least _ (by omega) (by omega) ((same _ d).trans (h.yes (by omega)))
  omega
end Seen

namespace Line
structure Exposed (P Q : Line) (x : Nat) : Prop where
  live : x < P.bound
  other : x < Q.bound
  same : ∀ i, i ≤ x → P.site i = Q.site i
  post : ∀ i, i ≤ x → P.post i = Q.post i
  theta : ∀ i, Seen x (P.theta i) (Q.theta i)
  delay : P.delay=Q.delay

namespace Exposed
variable {P Q : Line} {x : Nat} (h : P.Exposed Q x)
include h

theorem pick (i : Nat) : Seen x (P.pick i) (Q.pick i) :=
  Seen.scan h.same h.live h.other (Or.inl rfl)

theorem probe (i : Nat) : Seen x (P.probe i) (Q.probe i) :=
  Seen.scan h.same h.live h.other (h.theta _)

theorem force (i : Nat) : Seen x (P.force i) (Q.force i) :=
  Seen.scan h.post h.live h.other (Or.inl rfl)

theorem ordinary (i : Nat) : Seen x (P.ordinary i) (Q.ordinary i) := by
  unfold Line.ordinary
  rw [h.delay]
  exact Seen.scan h.same h.live h.other ((h.probe i).add _)

theorem next {i j : Nat} (q : Seen x i j) : Seen x (P.next i) (Q.next j) := by
  by_cases cur : i ≤ x
  · have ej := q.eq cur
    subst j
    have := h.live
    have := h.other
    rw [Line.next, Line.next, ite_eq_left (show i < P.bound by omega), ite_eq_left (show i < Q.bound by omega)]
    exact (h.ordinary i).meet (h.force i)
  · have := P.next_adv i
    have := Q.next_adv j
    unfold Seen at *
    omega

theorem orbit {i j : Nat} (q : Seen x i j) (k : Nat) :
    Seen x (P.chart.step i k) (Q.chart.step j k) := by
  induction k with
  | zero => exact q
  | succ k ih => exact h.next ih

theorem visits (k : Nat) :
    Seen x (P.chart.step (P.pick 0) k) (Q.chart.step (Q.pick 0) k) :=
  h.orbit (h.pick 0) k

end Exposed
end Line
end GSH.Recall

namespace GSH.Sites
open GSH.Recall
variable {s : Scale} {A : Type} {f : Nat → A}
  {P Q : Raw s} {x z i : Nat}

/-- The actual marker, center and compulsory procedures use the
same strict past, when enough letters from it are available. A
visible signal anchors all scalar choices strictly to its left by R.
No comparison of other scalar choices is assumed. -/
structure PastData (P Q : Raw s) (x : Nat) : Prop where
  live : x < P.stop
  next : x < Q.stop
  signal : ∀ z, z+s.R ≤ x → (P.signal z ↔ Q.signal z)
  center : ∀ i, i+4*s.R ≤ x → (P.center i ↔ Q.center i)
  choice : ∀ i, i+4*s.R ≤ x → (P.compulsory i ↔ Q.compulsory i)
  reset : ∀ z, z+s.R ≤ x → P.signal z → ∀ i, i+s.R ≤ z → P.scalar i=Q.scalar i

namespace PastData
variable (h : PastData P Q x)
include h

theorem inserted (e : i ≤ x) : P.insert i ↔ Q.insert i := by
  have := s.enough
  constructor <;> rintro ⟨c,k,rfl⟩ <;> unfold place at e
  · exact ⟨c,(h.center _ (by omega)).mp k,rfl⟩
  · exact ⟨c,(h.center _ (by omega)).mpr k,rfl⟩

theorem basic (e : i ≤ x) : P.base i ↔ Q.base i := by
  constructor <;> rintro ⟨w,k,rfl⟩
  · exact ⟨w,(h.signal _ (by omega)).mp k,rfl⟩
  · exact ⟨w,(h.signal _ (by omega)).mpr k,rfl⟩

theorem caught (e : i ≤ x) : P.caught i ↔ Q.caught i := by
  have := s.enough
  constructor <;> rintro ⟨c,k,r⟩ <;> unfold replaces at r
  · exact ⟨c,(h.center _ (by omega)).mp k,r⟩
  · exact ⟨c,(h.center _ (by omega)).mpr k,r⟩

theorem same (e : i ≤ x) : P.line.site i = Q.line.site i := by
  apply Bool.eq_iff_iff.mpr
  rw [P.detected,Q.detected]
  unfold Raw.site
  rw [h.inserted e,h.basic e,h.caught e]

theorem post (e : i ≤ x) : P.line.post i = Q.line.post i := by
  have := s.enough
  apply Bool.eq_iff_iff.mpr
  rw [P.required,Q.required]
  constructor <;> rintro ⟨c,k,rfl⟩ <;> unfold place at e
  · exact ⟨c,(h.choice _ (by omega)).mp k,rfl⟩
  · exact ⟨c,(h.choice _ (by omega)).mpr k,rfl⟩

theorem settled (B : Ends s f P) (M : Signals s f P)
    (current : P.site x) (order : i+s.δ+299*s.R ≤ x) :
    ∀ j, j ≤ i+294*s.R → P.scalar j=Q.scalar j := by
  obtain ⟨w,k,_,_⟩ := B.witness M current h.live
  have := s.enough
  intro j b
  exact h.reset w (by omega) k j (by omega)

theorem exposed (B : Ends s f P) (M : Signals s f P)
    (current : P.site x) : P.line.Exposed Q.line x := by
  refine ⟨h.live,h.next,fun _ e => h.same e,fun _ e => h.post e,?_,rfl⟩
  intro j
  change Seen x (P.theta j) (Q.theta j)
  by_cases wide : j+s.δ+299*s.R ≤ x
  · left
    unfold Raw.theta
    rw [h.settled B M current wide j (by omega)]
  · have := (P.threshold j).1
    have := (Q.threshold j).1
    right
    omega

end PastData
end GSH.Sites
