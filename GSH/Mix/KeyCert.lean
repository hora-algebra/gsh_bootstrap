module

public import GSH.Mix.Markers
public import GSH.Mix.Moving

@[expose] public section

/-!
Periodic certificates and visible raw answers of §§3.2, 4.4, 4.5, 4.7.
The letters can already be decorated. The search tape is the actual
strict forward marker tape defined in Keys.lean.
-/

set_option autoImplicit false
namespace GSH.Mix.Keys.Ranks
open GSH.Mix.Period GSH.Mix.Runs GSH.Mix.Moving

variable {A : Type} {n : Nat} {f h e : Int → A}
    {g q ρ x y l u c p b k t v U z M Γ R : Int} (r : Ranks A g n)

/-- The input letters themselves exclude every forward marker whose
key lies inside the indicated low-period word. -/
theorem excluded (low : Low (g-1) l u f) (before : l≤z+40*g)
    (after : z+60*g≤u) : ¬r.future f z := by
  intro hit
  exact hit.1 (restrict low before (by omega))

theorem gap (p : 0<g) (big : n*g+100*g≤R) (length : l+2*R≤u)
    (none : ∀ z, l≤z → z<u → ¬r.future f z) :
    Low (g-1) (l+R) (u-R) f := by
  have first := r.no_future (f:=f) (l:=l+R) (u:=u-R) p (by omega)
    (fun t lo hi => none t (by omega) (by omega))
  exact restrict first (by omega) (Int.le_refl _)

/-- When a first answer is not small, all cuts in the late band and
both collars lie on one phased period. The width upper bound is in
letters, as are the coordinates of the first answer. -/
theorem band (p : 0<g) (big : n*g+100*g≤R)
    (reading : First (r.future f) U x z)
    (far : 300*M+300*Γ≤z) (early : x≤Γ) (room : 0≤M)
    (collar : R≤Γ) :
    Low (g-1) (100*Γ-2*Γ) (M+2*Γ) f := by
  have nonneg := Int.mul_nonneg (show 0≤(n:Int) by omega) (Int.le_of_lt p)
  have a := r.gap (f:=f) (l:=x) (u:=z) (R:=R) p big (by omega) (by
      intro t lo hi mark
      have := reading.least t mark lo
      omega)
  exact restrict a (by omega) (by omega)

theorem certificate (low : Low (g-1) l u f)
    (left : l≤c-Γ) (right : c+Γ≤u) :
    ∃ q h, 0<q ∧ q<g ∧ Periodic q h ∧
      Same (c-Γ) c f h ∧ Same c (c+Γ) f h := by
  obtain ⟨q,h,p,s,per,eq⟩ := low
  by_cases order : 0≤Γ
  · exact ⟨q,h,p,by omega,per,fun i lo hi => eq i (by omega) (by omega),
      fun i lo hi => eq i (by omega) (by omega)⟩
  exact ⟨q,h,p,by omega,per,fun _ lo hi => False.elim (by omega),
    fun _ lo hi => False.elim (by omega)⟩

/-- Two independently checked collars require agreement of just q
encoded letters. -/
theorem certify (pq : 0<q) (small : q<g)
    (lhs : Periodic q h) (rhs : Periodic q e) (code : Same c (c+q) h e)
    (left : Same (c-Γ) c f h) (right : Same c (c+Γ) f e) :
    Low (g-1) (c-Γ) (c+Γ) f := by
  have eq := one_at pq lhs rhs (by omega) code
  subst e
  refine ⟨q,h,pq,by omega,lhs,?_⟩
  intro i lo hi
  by_cases side : i<c
  · exact left _ lo side
  · exact right _ (by omega) hi

theorem spacing (f : Int → A) (range : 3*ρ≤g) :
    Moving.Spaced (r.future f) ρ := by
  intro a b ha hb l u
  by_cases lt : a<b
  · have := r.fwd_space f a b ha hb lt
    omega
  by_cases gt : b<a
  · have := r.fwd_space f b a hb ha gt
    omega
  omega

/-- On a certified P agreement there is no unaccounted hit. The
unilateral right scan gives the genuine answer even when the original
representative is on the left. -/
theorem raw_agree (pg : 0<g) (big : 60*g≤Γ) (wide : R≤Γ)
    (period : Low (g-1) (c-Γ) (c+Γ) f) (start : x≤c)
    (stop : c≤U) (left : ∀ t, x≤t → t≤c-R → ¬r.future f t) :
    First (r.future f) U x z ↔ First (r.future f) U c z := by
  have veto : ∀ y, x≤y → y<c → ¬r.future f y := by
    intro y lo hi
    by_cases visible : y≤c-R
    · exact left y lo visible
    exact r.excluded period (by omega) (by omega)
  constructor
  · intro read
    have lo : c≤z := by
      by_cases a : c≤z
      · exact a
      exact False.elim (veto z read.lo (by omega) (read.hit (by omega)))
    exact ⟨lo,read.hi,read.hit,fun t ht ge => read.least t ht (by omega)⟩
  · intro read
    refine ⟨Int.le_trans start read.lo,read.hi,read.hit,?_⟩
    intro t ht ge
    by_cases see : c≤t
    · exact read.least t ht see
    exact False.elim (veto t ge (by omega) ht)

/-- On a disagreement the proposed certificate need not hold, but the
left test still confines every entry inaccessible to the right. -/
theorem raw_alternative (start : x≤c) (stop : c≤U)
    (left : ∀ t, x≤t → t≤c-R → ¬r.future f t)
    (read : First (r.future f) U x z) :
    c-R<z ∧ z<c ∨ First (r.future f) U c z := by
  by_cases visible : c≤z
  · exact Or.inr ⟨visible,read.hi,read.hit,fun t ht ge => read.least t ht (by omega)⟩
  have strict := read.hit (by omega)
  have fail : ¬ z≤c-R := fun le => left z read.lo le strict
  exact Or.inl ⟨by omega,by omega⟩

/-- In a common pure collar all relative forward observations agree
for cuts having the same phase, even for a different, earlier level's
literal key scale. -/
theorem common (pg : 0<g) (per : Periodic q h)
    (span : Same l u f h) (phase : x%q=y%q)
    (lower : l≤x+v ∧ l≤y+v) (upper : x+v+61*g≤u ∧ y+v+61*g≤u) :
    r.future f (x+v) ↔ r.future f (y+v) := by
  have agree : MatchAt f f (x+v+40*g-g) (y+v+40*g-g) (22*g) := by
    intro i lo hi
    rw [span _ (by omega) (by omega),span (y+v+40*g-g+i) (by omega) (by omega)]
    exact per.value (Residues.congr_add
      (Residues.congr_sub (Residues.congr_add (Residues.congr_add phase rfl) rfl) rfl) rfl)
  exact ⟨r.transport pg agree,r.transport pg agree.flip⟩

/-- The reference may vary across the entire pure band. Past the
marker-free collar the answer, representative and bit are absolute,
with no dependence on this variation. -/
theorem cross (pg : 0<g) (pure : Low (g-1) l u f) (start : x-ρ≥l)
    (end₀ : x+60*g≤u) (radius : 0<ρ) (stop : u-60*g≤U)
    {a : Reading} (read : Reads (r.future f) U U ρ x a) :
    First (r.future f) U (u-60*g) a.answer ∧
       a.back=false ∧ a.rep=a.answer := by
  have bound : u-60*g≤a.answer := by
    by_cases ge : u-60*g≤a.answer
    · exact ge
    have lo := read.first.lo
    exact False.elim (r.excluded (z:=a.answer) pure (by omega) (by omega)
      (read.first.hit (by omega)))
  have back : a.back=false := by
    cases h : a.back with
    | false => rfl
    | true =>
      obtain ⟨hit,lo,hi⟩ := read.backHit h
      exact False.elim (r.excluded pure (by omega) (by omega) hit)
  refine ⟨⟨bound,read.first.hi,read.first.hit,fun t ht ge =>
    read.first.least t ht (by omega)⟩,back,?_⟩
  rw [read.repEq back]
  have := read.first.hi
  split <;> omega

end GSH.Mix.Keys.Ranks
