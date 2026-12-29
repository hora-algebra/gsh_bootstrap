module

public import GSH.Mixed.Core.Sites

@[expose] public section

/-!
Ch. 13.1. Real breaks of long low intervals and the delayed chart.
The alphabet of f may itself be decorated. A real terminal failing
letter may also be a formal end symbol if no post from it is used.
-/
set_option autoImplicit false
namespace GSH.Sites
variable {s : Scale} {A : Type} {f : Nat → A} {a b p q : Nat}

def Per (f : Nat → A) (a b p : Nat) : Prop :=
  ∀ i, a ≤ i → i+p < b → f (i+p) = f i

def Low (s : Scale) (f : Nat → A) (a b : Nat) : Prop :=
  ∃ p, 0 < p ∧ p < s.g ∧ Per f a b p

def Key (s : Scale) (f : Nat → A) (i : Nat) : Prop :=
  ¬ Low s f i (i+20*s.g)

theorem Low.inside (h : Low s f a b) {u v : Nat} (l : a ≤ u) (r : v ≤ b) :
    Low s f u v := by
  obtain ⟨t,pos,small,rpt⟩ := h
  exact ⟨t,pos,small,fun i hi up => rpt i (by omega) (by omega)⟩

/-- The p-periodic continuation is forced by a second q-period
offering at least p+q common letters and one more actual letter. -/
theorem extend {u v : Nat} (pp : 0 < p) (pq : 0 < q)
    (width : a+p+q ≤ b) (room : u+p+q ≤ b) (later : b < v)
    (l : Per f a b p) (r : Per f u v q) : f b = f (b-p) := by
  have e1 := r (b-q) (by omega) (by omega)
  have e2 := l (b-p-q) (by omega) (by omega)
  have e3 := r (b-p-q) (by omega) (by omega)
  rw [show b-q+q=b by omega] at e1
  rw [show b-p-q+p=b-q by omega] at e2
  rw [show b-p-q+q=b-p by omega] at e3
  exact (e1.trans e2).trans e3.symm

structure Break (s : Scale) (f : Nat → A) (b : Nat) : Prop where
  wide : 100*s.R ≤ b
  last : ∃ p, 0 < p ∧ p < s.g ∧ Per f (b-100*s.R) b p ∧ f b ≠ f (b-p)

namespace Break

theorem gap (h : Break s f b) {u v : Nat}
    (other : Low s f u v) (later : b < v) : b < u+2*s.g := by
  obtain ⟨p,pp,lp,l,ne⟩ := h.last
  obtain ⟨q,pq,lq,r⟩ := other
  by_cases few : b < u+2*s.g
  · exact few
  have := s.large
  have := h.wide
  exact False.elim (ne (extend pp pq (by omega) (by omega) later l r))

theorem key (h : Break s f b) : Key s f (b+1-20*s.g) := by
  have := s.gap
  intro bad
  have := s.large
  have := h.wide
  have := h.gap bad (by omega)
  omega

theorem separate (h : Break s f b) {c : Nat} (k : Break s f c) (o : b < c) :
    b+100*s.R < c+2*s.g := by
  obtain ⟨p,pp,lp,l,_⟩ := k.last
  have := h.gap ⟨p,pp,lp,l⟩ o
  have := k.wide
  omega
end Break

/-- The earlier room and the full window for domination are
required only when an actual inserted site needs its signal. -/
structure Signals (s : Scale) (f : Nat → A) (T : Raw s) : Prop where
  select : ∀ z, T.signal z → Key s f (z+40*s.g)
  spacing : ∀ x y, x < y → T.signal x → T.signal y → x+s.g ≤ y
  firstBreak : ∀ b, b+s.R < T.stop → Break s f b →
    ∃ z, T.signal z ∧ z+60*s.g=b+1

structure Ends (s : Scale) (f : Nat → A) (T : Raw s) where
  room : 100*s.g ≤ s.R
  br : Nat → Nat
  actual : ∀ c, T.center c → Break s f (br c)
  close : ∀ c, T.center c → br c ≤ c+10*s.g ∧ c ≤ br c+10*s.g
  unique : ∀ c d, T.center c → T.center d → br c = br d → c = d
  long : ∀ c, T.compulsory c → 8*s.δ ≤ br c ∧ Low s f (br c-8*s.δ) (br c)

namespace Ends
variable {T : Raw s} (B : Ends s f T) (M : Signals s f T)
variable {u c x : Nat}

theorem ordered (l : T.center u) (r : T.center c) (o : u < c) :
    B.br u < B.br c := by
  by_cases h : B.br u < B.br c
  · exact h
  have k : B.br c < B.br u := by
    have n : B.br u ≠ B.br c := fun e => Nat.ne_of_lt o (B.unique _ _ l r e)
    omega
  have := (B.actual _ r).separate (B.actual _ l) k
  have := B.close _ l
  have := B.close _ r
  have := B.room
  omega

include B in
theorem separation (l : T.center u) (r : T.center c) (o : u < c) :
    u+99*s.R ≤ c := by
  have := (B.actual _ l).separate (B.actual _ r) (B.ordered l r o)
  have := B.close _ l
  have := B.close _ r
  have := B.room
  omega

include B M in
theorem valid : T.Valid := by
  refine ⟨M.spacing,?_,?_,?_⟩
  · intro x y o l r
    have := B.separation l r o
    have := B.room
    omega
  · intro z d k h before
    have := B.close d (T.designated _ h)
    have := B.room
    obtain ⟨_,low⟩ := B.long _ h
    by_cases far : z+6*s.δ ≤ d
    · exact far
    have := s.enough
    exact False.elim (M.select _ k (low.inside (by omega) (by omega)))
  · intro i d h k o
    have := B.close _ h
    have := B.close _ (T.designated _ k)
    have := B.room
    obtain ⟨_,low⟩ := B.long _ k
    have := (B.actual _ h).gap low (B.ordered h (T.designated _ k) o)
    have := (B.actual _ h).wide
    have := s.enough
    omega

include B M in
theorem witness (hx : T.site x) (live : x < T.stop) :
    ∃ z, T.signal z ∧ z+s.δ ≤ x+4*s.R ∧ x ≤ z+s.δ+4*s.R := by
  rcases hx with ⟨d,h,rfl⟩|⟨⟨z,h,rfl⟩,_⟩
  · unfold place at live ⊢
    have k := B.actual _ h
    have := s.gap
    have := k.wide
    have := B.close _ h
    have := B.room
    have := s.enough
    obtain ⟨z,a,_⟩ := M.firstBreak _ (by omega) k
    exact ⟨z,a,by omega, by omega⟩
  · exact ⟨z,h,by omega,by omega⟩

include B M in
theorem vacant (low : Low s f a b)
    (l : a+s.δ+10*s.R ≤ x) (r : x+10*s.R ≤ b+s.δ)
    (live : x < T.stop) : ¬ T.site x := by
  intro hx
  obtain ⟨z,hz,_,_⟩ := B.witness M hx live
  have := B.room
  exact M.select _ hz (low.inside (by omega) (by omega))

include M in
theorem before (post : T.center c) (low : Low s f a (B.br c))
    (l : a+s.δ+10*s.R ≤ x) (r : x < place s c) : ¬ T.site x := by
  have := B.close _ post
  have := B.room
  unfold place at r
  rintro (⟨u,h,rfl⟩|⟨⟨z,h,rfl⟩,no⟩)
  · unfold place at l r
    have := B.close _ h
    have := (B.actual _ h).gap low (B.ordered h post (by omega))
    omega
  · have below : z+s.δ+s.R+2*s.R < c+s.δ := by
      by_cases ok : z+s.δ+s.R+2*s.R < c+s.δ
      · exact ok
      exact False.elim (no ⟨c,post,by unfold replaces; omega⟩)
    exact M.select _ h (low.inside (by omega) (by omega))

include M in
theorem first_post (post : T.center c) (low : Low s f a (B.br c))
    (l : a+s.δ+10*s.R ≤ x) (r : x ≤ place s c) (live : place s c < T.stop) :
    T.line.pick x = place s c := by
  have k : T.line.site (place s c) := (T.detected _).mpr (Or.inl ⟨c,post,rfl⟩)
  have found := GSH.Recall.search T.line.site T.stop x
  have up := found.least _ r live k
  have dn := found.lower
  have ok := (T.detected _).mp (found.yes (by omega))
  unfold GSH.Recall.Line.pick
  change GSH.Recall.first T.line.site T.stop x = _
  by_cases lower : GSH.Recall.first T.line.site T.stop x < place s c
  · exact False.elim (B.before M post low (by omega) lower ok)
  omega
end Ends
end GSH.Sites
