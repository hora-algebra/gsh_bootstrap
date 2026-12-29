module

public import GSH.Mix.Keys

@[expose] public section

/-!
Consequences of the one-sided 61g literal-key markers. The
domination distance can be large. At the end of a long pure interval
we instead use a forced marker at an exact location.
-/

set_option autoImplicit false
namespace GSH.Mix.Keys.Ranks
open GSH.Mix.Period GSH.Mix.Runs GSH.Mix.Microscopic GSH.Mix.Aligned

variable {A : Type} {n : Nat} {f h : Int → A}
    {g q x y l u t p b k m Q : Int} (r : Ranks A g n)

/-- The forward signal that certifies the post lies exactly 60g−1
positions before the failing letter, independently of domination. -/
theorem break_marker (_p : 0<g) (short : 0<q ∧ q<g)
    (word : Periodic q h) (before : Same (t+1-20*g) t f h)
    (fails : f t≠h t) :
    r.future f (t+1-60*g) ∧ r.past f (t+1+40*g) := by
  have a : eligible f g (t+1-20*g) := by
    rintro ⟨v,e,pv,sv,per,z⟩
    have same : h=e := fine_wilf (l:=t+1-20*g) (r:=t) short.1 pv word per
      (by have := short.2;omega)
      (fun i lo hi => (before i lo hi).symm.trans (z i lo (by omega)))
    subst e
    exact fails (z t (by omega) (by omega))
  have b : priority f g (t+1-20*g) := by
    refine ⟨q,h,short.1,by have := short.2;omega,word,?_⟩
    intro i lo hi
    exact before i lo (by omega)
  unfold future past
  rw [show t+1-60*g+40*g=t+1-20*g by omega,show t+1+40*g-60*g=t+1-20*g by omega]
  exact ⟨r.selected a b,r.selected a b⟩

theorem no_future (p : 0<g) (nonempty : l≤u)
    (none : ∀ z, l-n*g-60*g≤z → z≤u+n*g-60*g → ¬r.future f z) :
    Low (g-1) (l-20*g) u f := by
  apply chain (by omega) nonempty
  intro i li hi
  by_cases small : Low (g-1) (i-20*g) i f
  · exact small
  have eligible : eligible f g (i-20*g) := by
    unfold eligible
    rwa [Int.sub_add_cancel]
  obtain ⟨z,mark,a,b⟩ := r.domination p eligible
  exact False.elim (none (z-40*g) (by omega) (by omega)
    (by unfold future; rw [Int.sub_add_cancel]; exact mark))

theorem no_past (p : 0<g) (nonempty : l≤u)
    (none : ∀ z, l-n*g+40*g≤z → z≤u+n*g+40*g → ¬r.past f z) :
    Low (g-1) (l-20*g) u f := by
  apply chain (by omega) nonempty
  intro i li hi
  by_cases small : Low (g-1) (i-20*g) i f
  · exact small
  have eligible : eligible f g (i-20*g) := by
    unfold eligible
    rwa [Int.sub_add_cancel]
  obtain ⟨z,mark,a,b⟩ := r.domination p eligible
  exact False.elim (none (z+60*g) (by omega) (by omega)
    (by unfold past; rw [Int.add_sub_cancel]; exact mark))

theorem shift_by_period (p : 0<g) (period : Periodic q f) :
    Periodic q (r.chosen f) := by
  intro x
  have letters : MatchAt f f (x-g) (x+q-g) (22*g) := by
    intro i _ _
    rw [show x+q-g+i=x-g+i+q by omega,period]
  exact propext ⟨r.transport p letters.flip,r.transport p letters⟩

theorem circular (p : 0<g) (period : Periodic q f) :
    Periodic q (r.past f) ∧ Periodic q (r.future f) := by
  have h := r.shift_by_period p period
  constructor
  · intro x
    unfold past
    rw [show x+q-60*g=x-60*g+q by omega,h]
  · intro x
    unfold future
    rw [show x+q+40*g=x+40*g+q by omega,h]

theorem dichotomy (p : 0<g) (period : Least q f) :
    (∃ x, r.past f x) ↔ g≤q := by
  constructor
  · rintro ⟨x,hx⟩
    have py : r.past f (x+q) := by rw [(r.circular p period.2.1).1];exact hx
    have pq := period.1
    have := r.bwd_space _ _ _ hx py (by omega)
    omega
  · intro cap
    by_cases yes : ∃ x, r.past f x
    · exact yes
    have pq := period.1
    have small := r.no_past (f:=f) (l:=0) (u:=2*q) p (by omega)
      (fun z _ _ hz => yes ⟨z,hz⟩)
    exact False.elim (clash period (by omega) (by omega) small)


/-- The large microscopic cutoff can be chosen after the microscopic
marker rule. Thus it can absorb the domination distance for this rule.
The high-site value of g, chosen later, is unrelated to this cutoff. -/
theorem aperiodic_marker (p : 0<g) (bound : n*g+100*g≤Q)
    (period : Least q f) (large : Q<q) :
    ∃ z, r.past f z ∧ ¬Low Q (z-300*Q) z f := by
  have nz := Int.mul_nonneg (show 0≤(n:Int) by omega) (Int.le_of_lt p)
  obtain ⟨v,_,bad⟩ := obstruction period large (by omega : 2*Q+1≤4*Q) 0
  by_cases seen : ∃ z, v≤z ∧ z≤v+100*Q ∧ r.past f z
  · obtain ⟨z,a,b,c⟩ := seen
    exact ⟨z,c,fun h => bad (restrict h (by omega) a)⟩
  have zone := r.no_past (f:=f) (l:=v+2*Q) (u:=v+10*Q) p (by omega)
    (fun z l h c => seen ⟨z,by omega,by omega,c⟩)
  obtain ⟨j,h,pj,sj,per,agrees⟩ := zone
  have fail : ∃ t, v+10*Q≤t ∧ f t≠h t := by
    by_cases ex : ∃ t, v+10*Q≤t ∧ f t≠h t
    · exact ex
    have same : f=h := fine_wilf (l:=v+10*Q) (r:=v+10*Q+q+j)
      period.1 pj period.2.1 per (by omega)
      (fun i lo _ => Classical.byContradiction (fun no => ex ⟨i,lo,no⟩))
    subst h
    have := period.2.2 _ pj per
    omega
  obtain ⟨t,late,stop,all⟩ := earliest fail
  have prefixOk : Same (t-4*Q) t f h := by
    intro i lo hi
    by_cases early : i<v+10*Q
    · exact agrees i (by omega) early
    · exact Classical.byContradiction (all i (by omega) hi)
  have signal := r.break_marker p (q:=j) ⟨pj,by omega⟩ per
    (fun i lo hi => prefixOk i (by omega) hi) stop
  refine ⟨_,signal.2,?_⟩
  rintro ⟨u,k,pu,cap,b,e⟩
  have same : h=k := fine_wilf (l:=t-4*Q) (r:=t) pj pu per b (by omega)
    (fun i lo hi => (prefixOk _ lo hi).symm.trans (e i (by omega) (by omega)))
  subst k
  exact stop (e t (by omega) (by omega))

theorem shifted (p : 0<g) (klarge : 61*g≤k) :
    Terminal.FutureRule (fun f x => r.past f (x+k)) k := by
  intro f h t e marker
  exact r.bwd p f h _ (fun i lo hi => e _ (by omega) hi) marker

theorem alignment (p : 0<g) (bound : n*g+100*g≤Q)
    (period : Least q f) (large : Q<q) (look : k+12*b≤q)
    (pm : 0<m) (pb : m<b) (gap : 12*b<g) :
    ∃ z a c t h,
      Choice (r.past f) (fun x => r.past f (x+k)) z q k b m a c t h ∧
      ¬Low Q (c-400*Q) c f ∧ ∀ x, a≤x → x<a+m → ¬Low Q (x-400*Q) x f := by
  obtain ⟨z,hz,bad⟩ := r.aperiodic_marker p bound period large
  have future : Spaced (fun x => r.past f (x+k)) g := by
    intro x y hx hy lt
    have := r.bwd_space _ (x+k) (y+k) hx hy (by omega)
    omega
  have top : r.past f (z+q-k+k) := by
    rw [Int.sub_add_cancel,(r.circular p period.2.1).1]
    exact hz
  obtain ⟨a,c,t,h,choice⟩ := select pm pb gap look (r.bwd_space f) future hz top
  have := choice.aligned
  have := choice.window
  have nz := Int.mul_nonneg (show 0≤(n:Int) by omega) (Int.le_of_lt p)
  refine ⟨z,a,c,t,h,choice,extend_bad (by omega) bad (by omega) (by omega),?_⟩
  exact fun _ lo hi => extend_bad (by omega) bad (by omega) (by omega)

end GSH.Mix.Keys.Ranks
