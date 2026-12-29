module

public import GSH.Mixed.Core.References

@[expose] public section

/-!
Sufficient visible-list geometry in Chapter 13.4. A single
undisclosed compulsory bit at the *first* entry does not affect
any of the outgoing count choices on the list.
-/
set_option autoImplicit false
namespace GSH.Sites
open GSH.Recall
variable {s : Scale} {A : Type} {f : Nat → A} {a b c p r x y z θ t h o : Nat}
  {T : Raw s}

def front (s : Scale) (c θ : Nat) := c+s.δ+400*s.R+θ

noncomputable def offered (T : Raw s) (c θ : Nat) := T.line.pick (front s c θ)

theorem cleared (clear : T.line.Clear (front s c θ) h)
    (l : c ≤ b+h) (u : b ≤ c+h) :
    offered T c θ=offered T b θ :=
  clear.move (by unfold front; omega) (by unfold front; omega)

theorem unshifted (size : 1000000000*s.R ≤ s.δ)
    (old : T.site p) (valid : T.Valid) (angle : θ ≤ s.g)
    (l : p ≤ c+s.R) (u : c ≤ p+s.R)
    (live : T.line.next p < T.stop) :
    p+s.δ+250*s.R ≤ offered T c θ ∧
    T.line.Visible s.δ (offered T c θ) (T.line.next p) ∧
    T.line.clock s.δ (offered T c θ) ≤ T.line.clock s.δ p+100*s.δ := by
  have := s.large
  have metric := T.measured valid
  have stop : T.line.next p<T.line.bound := live
  have := metric.steps_long ((T.detected _).mpr old) stop
  obtain ⟨seen,_,near⟩ := Line.next_visible metric
    (t:=front s c θ) (p:=p) (by unfold front; omega) (by unfold front; omega) stop
  have lower : min (front s c θ) T.line.bound ≤ offered T c θ := (search _ _ _).lower
  have pos : offered T c θ ≤ T.line.next p := seen.after
  exact ⟨by unfold front at lower; omega,seen,near⟩

namespace Ends
variable (B : Ends s f T) (M : Signals s f T)
include B M

theorem same_gap (low : Low s f a b)
    (l : a+s.δ+10*s.R ≤ x) (r : x+10*s.R ≤ b+s.δ)
    (l' : a+s.δ+10*s.R ≤ y) (r' : y+10*s.R ≤ b+s.δ) :
    T.line.pick x = T.line.pick y := by
  by_cases o : x ≤ y
  · apply T.line.gap_pick o
    intro j live ok _ _
    exact B.vacant M low (by omega) (by omega) live ((T.detected _).mp ok)
  · symm
    apply T.line.gap_pick (by omega)
    intro j live ok _ _
    exact B.vacant M low (by omega) (by omega) live ((T.detected _).mp ok)

theorem common_low (low : Low s f a b) (bit : θ ≤ s.g) (bit' : o ≤ s.g)
    (l : a ≤ x+300*s.R) (r : x+500*s.R ≤ b)
    (l' : a ≤ y+300*s.R) (r' : y+500*s.R ≤ b) :
    offered T x θ = offered T y o := by
  have := s.large
  exact B.same_gap M low (by unfold front; omega) (by unfold front; omega)
    (by unfold front; omega) (by unfold front; omega)

/-- A terminal directed point may be far from the original visit,
but is within 1000Y_s of a true attempted break. -/
theorem directed (large : 1000000000*s.R ≤ s.δ)
    (old : T.site p) (live : T.line.next p < T.stop)
    (trial : Trial s f T.stop p r) (permitted : ¬ Suppress B r (T.line.next p))
    (late : c ≤ r+100000000*s.R) (angle : θ ≤ s.g) :
    front s c θ ≤ T.line.next p := by
  have after := T.line.next_adv p
  have inside : p < T.line.bound := Nat.lt_trans after live
  have form : T.line.next p=T.line.ordinary p ∨ T.line.next p=T.line.force p := by
    rw [Line.next,ite_eq_left inside]
    omega
  have := B.room
  rcases form with e|e
  · rw [e] at live ⊢
    have := B.ordinary_front M trial live
    unfold front
    omega
  · have force : IsFirst T.line.post T.stop (p+1) (T.line.force p) := search _ _ _
    obtain ⟨u,k,d⟩ := (T.required _).mp (force.yes (by omega))
    rw [e,d] at after live permitted ⊢
    have far : ¬ B.br u ≤ r+200000000*s.R := by
      intro near
      exact permitted ⟨u,k,by unfold place; omega,B.same_break M large k old after live trial near,rfl⟩
    have := B.close u (T.designated _ k)
    unfold front place
    omega

theorem terminal_list (large : 1000000000*s.R ≤ s.δ)
    (old : T.site p) (live : T.line.next p < T.stop)
    (trial : Trial s f T.stop p r) (permitted : ¬ Suppress B r (T.line.next p))
    (early : p ≤ c+100000001*s.R)
    (late : c ≤ r+100000000*s.R) (angle : θ ≤ s.g) :
    T.line.Visible s.δ (offered T c θ) (T.line.next p) ∧ p ≤ offered T c θ ∧
    T.line.clock s.δ (offered T c θ) ≤ T.line.clock s.δ p+100*s.δ := by
  have first := B.directed M large old live trial permitted late angle
  exact Line.next_visible (T.measured (B.valid M)) (by unfold front; omega) first live

/-- The visible threshold of a U can be strictly earlier than the
slot. Even in that case its first site must lie past the slot. -/
theorem low_slot (large : 1000000000*s.R ≤ s.δ)
    (post : T.center c) (low : Low s f a (B.br c))
    (openAt : x < T.stop) (endGap : x ≤ c)
    (prefixRoom : a ≤ y+300*s.R) (short : y ≤ x+100*s.δ+3*s.g)
    (angle : θ ≤ s.g) :
    x < offered T y θ ∧ front s y θ ≤ x+105*s.δ := by
  have := s.large
  refine ⟨?_,by unfold front; omega⟩
  have e : IsFirst T.line.site T.stop (front s y θ) (offered T y θ) := search _ _ _
  apply Nat.lt_of_not_le
  intro earlier
  have := e.lower
  have := s.gap
  unfold front at *
  exact B.before M post low (by omega) (by unfold place; omega)
    ((T.detected _).mp (e.yes (by omega)))

theorem start (large : 1000000000*s.R ≤ s.δ)
    (post : T.center c) (low : Low s f a (B.br c))
    (openAt : x < T.stop) (endGap : x ≤ c)
    (prefixRoom : a ≤ y+300*s.R) (short : y ≤ x+100*s.δ+3*s.g)
    (angle : θ ≤ s.g)
    (legal : o<T.line.bound → T.line.site o)
    (origin : T.line.clock s.δ o ≤ T.line.clock s.δ x+100*s.δ)
    (inWord : T.line.startAt o (offered T y θ) < T.stop) :
    let w := T.line.startAt o (offered T y θ)
    T.line.Visible s.δ (offered T y θ) w ∧ T.line.Based o w ∧ x < w ∧
    T.line.clock s.δ w ≤ T.line.clock s.δ x+245*s.δ ∧
    T.line.label o w ≤ T.line.label o x+50 := by
  obtain ⟨passed,reach⟩ := B.low_slot M large post low openAt endGap prefixRoom short angle
  exact Line.low_start (T.measured (B.valid M)) legal origin passed reach inWord

/-- A hidden bit can belong only to the initial entry if it is in
the visible list at all. -/
theorem header (center : T.center c) (low : Low s f a (B.br c))
    (past : a+s.δ+10*s.R ≤ t) (visible : T.line.pick t ≤ place s c)
    (live : place s c < T.stop) :
    T.line.pick t=place s c := by
  have e : min t T.stop ≤ T.line.pick t := (search _ _ _).lower
  exact B.first_post M center low past (by omega) live

end Ends
end GSH.Sites

namespace GSH.Recall.Line
variable {P Q : Line} {t : Nat}

structure Right (P Q : Line) (t : Nat) : Prop where
  stop : P.bound=Q.bound
  read : ∀ i, t ≤ i → i < P.bound → P.site i=Q.site i
  hidden : ∀ i, P.pick t ≤ i → i<P.bound → P.post i ≠ Q.post i → P.pick t=i
  threshold : ∀ i, t ≤ i → P.theta i=Q.theta i
  delay : P.delay=Q.delay

theorem Right.list (h : P.Right Q t) (live : P.pick t<P.bound) :
    P.pick t=Q.pick t ∧ P.Common Q (P.pick t) := by
  have e : min t P.bound ≤ P.pick t := (search _ _ _).lower
  have := P.ahead (P.pick t)
  constructor
  · unfold pick
    rw [←h.stop]
    exact search_change h.read
  · refine ⟨h.stop,fun i k => h.read _ (by omega),?_,fun i k => h.threshold _ (by omega),h.delay⟩
    intro i k yes
    exact Classical.byContradiction (fun no => Nat.ne_of_lt k (h.hidden _ (Nat.le_of_lt k) yes no))

end GSH.Recall.Line
