module

public import GSH.Mixed.Core.Cost

@[expose] public section

/-!
Actual count/rank naming and residuals for Section 21,
with a finite endpoint, general hits that can precede a default
destination, and the universal right table over the visible first ranks.
Every rank here is one based except the internal Line.rank.
-/

set_option autoImplicit false
namespace GSH.Recall.Line

structure Name where
  count : Nat
  index : Nat
  deriving DecidableEq, Repr

variable (A : Line) (δ g : Nat)

/-- Conditions checked to recognize the k-th site in (21.3). -/
structure Names (start q : Nat) (name : Name) : Prop where
  alive : q < A.bound
  isSite : A.site q
  before : A.chart.step start name.count < q
  minCost : A.clock δ (A.chart.step start name.count) + 1000*δ ≤ A.clock δ q
  maxCost : A.clock δ q ≤ A.clock δ (A.chart.step start name.count) + 2000*δ
  ordinal : name.index =
    A.rank δ (A.clock δ (A.chart.step start name.count) + 1000*δ) q + 1

/-- A proposed first counting site for a physical right. -/
structure Visible (a x : Nat) : Prop where
  live : x < A.bound
  valid : A.site x
  after : a ≤ x
  close : A.clock δ x ≤ A.clock δ a + 300*δ

def slot (a x : Nat) := A.rank δ (A.clock δ a) x + 1

variable {A δ g}

theorem Names.unique {s q r : Nat} {n : Name}
    (a : A.Names δ s q n) (b : A.Names δ s r n) : q = r :=
  A.rank_unique δ a.isSite b.isSite a.minCost b.minCost
    (Nat.succ.inj (a.ordinal.symm.trans b.ordinal))

theorem Visible.unique {a x y : Nat}
    (f : A.Visible δ a x) (g : A.Visible δ a y)
    (e : A.slot δ a x = A.slot δ a y) : x = y :=
  A.rank_unique δ f.valid g.valid
    (A.ordered δ f.after) (A.ordered δ g.after) (Nat.succ.inj e)

theorem Names.reference_live {s q : Nat} {name : Name}
    (n : A.Names δ s q name) : A.chart.step s name.count < A.bound :=
  Nat.lt_trans n.before n.alive

theorem Names.delay_bound {s q i : Nat} {n : Name}
    (name : A.Names δ s q n) (h : A.Measured δ g)
    (start : A.site s) (earlier : A.chart.step (A.chart.step s n.count) i ≤ q) :
    i ≤ 400 := by
  have z : A.site (A.chart.step s n.count) := by
    by_cases old : n.count = 0
    · rw [old]; exact start
    · exact A.iterate_sites (by omega) name.reference_live
  have a := h.interval_low z (Nat.lt_of_le_of_lt earlier name.alive)
  have b := A.ordered δ earlier
  have c := name.maxCost
  exact Nat.le_of_mul_le_mul_right (c:=δ) (by omega) h.pos

theorem Names.rank_bounds {s q : Nat} {n : Name}
    (name : A.Names δ s q n) (h : A.Measured δ g) :
    1 ≤ n.index ∧ n.index ≤ (2001*δ)/g + 2 := by
  rw [name.ordinal]
  have i := h.rank_index (k:=2001*δ) name.isSite name.alive name.minCost
    (by have := name.maxCost; omega)
  omega

theorem Visible.rank_bounds {a x : Nat} (f : A.Visible δ a x) (h : A.Measured δ g) :
    1 ≤ A.slot δ a x ∧ A.slot δ a x ≤ (301*δ)/g+2 := by
  have i := h.rank_index (k:=301*δ) f.valid f.live (A.ordered δ f.after)
    (by have := f.close; omega)
  unfold slot
  omega

namespace Measured
variable (h : A.Measured δ g)
include h

/-- From p take the first default visit whose clock reaches T.
The open endpoint q and the right margin ensure this site exists. -/
theorem bracket {p q T : Nat} (openEnd : q < A.bound)
    (left : A.clock δ p ≤ T) (right : T + 100*δ < A.clock δ q) :
    ∃ n, A.chart.step p n < q ∧ T ≤ A.clock δ (A.chart.step p n) ∧
      A.clock δ (A.chart.step p n) ≤ T + 100*δ := by
  have pq : p < q := by
    by_cases h : q ≤ p
    · have := A.ordered δ h; omega
    · omega
  by_cases hit : T ≤ A.clock δ p
  · exact ⟨0,pq,hit,by simp; omega⟩
  have p' := h.cost_high (Nat.lt_trans pq openEnd)
  by_cases here : T ≤ A.clock δ (A.next p)
  · have next : A.next p < q := by
      by_cases h : q ≤ A.next p
      · have := A.ordered δ h; omega
      · omega
    exact ⟨1,next,here,by change A.clock δ (A.next p) ≤ _; omega⟩
  obtain ⟨n,b,m,t⟩ := bracket openEnd (Nat.le_of_not_ge here) right
  refine ⟨1+n,?_⟩
  rw [A.chart.step_add]
  exact ⟨b,m,t⟩
termination_by q-p
decreasing_by
  have := A.next_adv p
  omega

theorem locate {p q : Nat} (openEnd : q < A.bound) (site : A.site q)
    (far : A.clock δ p + 1800*δ ≤ A.clock δ q) :
    ∃ n, A.Names δ p q n ∧ A.clock δ (A.chart.step p n.count) + 1700*δ ≤ A.clock δ q ∧
      A.clock δ q ≤ A.clock δ (A.chart.step p n.count) + 1800*δ := by
  have d := h.pos
  obtain ⟨n,pre,meet,near⟩ := h.bracket (p:=p) (T:=A.clock δ q-1800*δ)
    openEnd (by omega) (by omega)
  let k := A.rank δ (A.clock δ (A.chart.step p n)+1000*δ) q + 1
  exact ⟨⟨n,k⟩,⟨openEnd,site,pre,by change A.clock δ (A.chart.step p n) + _ ≤ _; omega,
    by change _ ≤ A.clock δ (A.chart.step p n) + _; omega,rfl⟩,
    by change A.clock δ (A.chart.step p n) + _ ≤ _; omega,
    by change _ ≤ A.clock δ (A.chart.step p n) + _; omega⟩

/-- Every hit in the advertised high band is nameable from every
first counting site within the physical 500-cost allowance. -/
theorem high {p q s H : Nat} (large : 100 ≤ H)
    (now : A.site s) (early : p ≤ s) (front : A.clock δ s ≤ A.clock δ p + 500*δ)
    (live : q < A.bound) (site : A.site q)
    (a : A.clock δ p + 100*(H*δ) ≤ A.clock δ q)
    (b : A.clock δ q ≤ A.clock δ p + 110*(H*δ)) :
    ∃ n, A.Names δ s q n ∧ (H+1)/2 ≤ n.count ∧ n.count ≤ 30*H := by
  have d := h.pos
  have size := Nat.mul_le_mul_right δ large
  have start := A.ordered δ early
  obtain ⟨n,name,lo,hi⟩ := h.locate (p:=s) live site (by omega)
  have lower := h.interval_low now name.reference_live
  have upper := h.interval_high_live name.reference_live
  have l : H ≤ 2*n.count := by
    apply Nat.le_of_mul_le_mul_right _ d
    rw [Nat.mul_assoc]
    omega
  have u : n.count ≤ 30*H := by
    apply Nat.le_of_mul_le_mul_right _ d
    rw [Nat.mul_assoc]
    omega
  exact ⟨n,name,by omega,u⟩

theorem high_orbit {p q s H n : Nat} (large : 100 ≤ H)
    (now : A.site s) (early : p ≤ s) (front : A.clock δ s ≤ A.clock δ p + 500*δ)
    (live : q < A.bound)
    (a : A.clock δ p + 100*(H*δ) ≤ A.clock δ q)
    (b : A.clock δ q ≤ A.clock δ p + 110*(H*δ))
    (orbit : A.chart.step s n = q) :
    (H+1)/2 ≤ n ∧ n ≤ 30*H := by
  have lv : A.chart.step s n < A.bound := by rwa [orbit]
  have lower := h.interval_low now lv
  have upper := h.interval_high_live lv
  rw [orbit] at lower upper
  have start := A.ordered δ early
  have d := h.pos
  have size := Nat.mul_le_mul_right δ large
  have l : H ≤ 2*n := by
    apply Nat.le_of_mul_le_mul_right _ d
    rw [Nat.mul_assoc]
    omega
  have u : n ≤ 30*H := by
    apply Nat.le_of_mul_le_mul_right _ d
    rw [Nat.mul_assoc]
    omega
  exact ⟨by omega,u⟩


/-- Uniformity is over all first ranks on this suffix. The choice is
indexed by the slot and cannot use which physical left will meet it. -/
theorem high_table {p q a H : Nat} (large : 100 ≤ H)
    (early : p ≤ a) (front : A.clock δ a ≤ A.clock δ p + 200*δ)
    (live : q < A.bound) (site : A.site q)
    (lo : A.clock δ p + 100*(H*δ) ≤ A.clock δ q)
    (hi : A.clock δ q ≤ A.clock δ p + 110*(H*δ)) :
    ∃ table : Nat → Name,
    (∀ j, (table j).count ≤ 30*H ∧ (table j).index ≤ (2001*δ)/g+2) ∧
    ∀ s, A.Visible δ a s →
      let j := A.slot δ a s
      1 ≤ j ∧ j ≤ (301*δ)/g+2 ∧
      (H+1)/2 ≤ (table j).count ∧ (1 ≤ (table j).index) ∧ A.Names δ s q (table j) := by
  let ok (j : Nat) (n : Name) :=
    n.count ≤ 30*H ∧ n.index ≤ (2001*δ)/g+2 ∧
    ∀ s, A.Visible δ a s → A.slot δ a s = j →
       (H+1)/2 ≤ n.count ∧ 1 ≤ n.index ∧ A.Names δ s q n
  have existsOne (j : Nat) : ∃ n, ok j n := by
    by_cases fit : ∃ s, A.Visible δ a s ∧ A.slot δ a s = j
    · obtain ⟨s,f,e⟩ := fit
      have le := Nat.le_trans early f.after
      have atMost : A.clock δ s ≤ A.clock δ p + 500*δ := by have := f.close; omega
      obtain ⟨n,name,c,b⟩ := h.high large f.valid le atMost live site lo hi
      refine ⟨n,b,(name.rank_bounds h).2,?_⟩
      intro t ft et
      have same := ft.unique f (et.trans e.symm)
      subst t
      exact ⟨c,(name.rank_bounds h).1,name⟩
    · refine ⟨⟨0,0⟩,Nat.zero_le _,Nat.zero_le _,?_⟩
      exact fun s f e => False.elim (fit ⟨s,f,e⟩)
  let table (j : Nat) := Classical.choose (existsOne j)
  have cert (j : Nat) : ok j (table j) := Classical.choose_spec (existsOne j)
  exact ⟨table,fun j => ⟨(cert j).1,(cert j).2.1⟩,fun s f =>
    ⟨(f.rank_bounds h).1,(f.rank_bounds h).2,(cert _).2.2 s f rfl⟩⟩

theorem low {s q m M : Nat} (live : q < A.bound) (site : A.site q)
    (far : A.clock δ s + 100*((m+1)*δ) + 3000*δ < A.clock δ q)
    (cap : A.Fewer s M q) :
    ∃ n, A.Names δ s q n ∧ m ≤ n.count ∧ n.count < M := by
  obtain ⟨n,name,_,hi⟩ := h.locate (p:=s) live site (by omega)
  have upper := h.interval_high_live name.reference_live
  have edge := (A.fewer_iff (Nat.le_of_lt live)).mp cap
  have l : m ≤ n.count := by
    apply Nat.le_of_mul_le_mul_right _ h.pos
    rw [Nat.add_mul, Nat.one_mul] at far
    omega
  have u : n.count < M := by
    by_cases e : M ≤ n.count
    · have := A.chart.order_time e s
      have := name.before
      omega
    · omega
  exact ⟨n,name,l,u⟩

theorem low_orbit {s q m M n : Nat} (live : q < A.bound)
    (far : A.clock δ s + 100*(m*δ) ≤ A.clock δ q)
    (cap : A.Fewer s M q) (hit : A.chart.step s n = q) :
    m ≤ n ∧ n ≤ M := by
  have l : A.chart.step s n < A.bound := by rwa [hit]
  have up := h.interval_high_live l
  rw [hit] at up
  exact ⟨Nat.le_of_mul_le_mul_right (by omega) h.pos,(A.ordinal live hit).mp cap⟩

/-- A general order interrupted far enough from its eventual payment
can be resumed by a count to its reference. This proves the reserve
for the interior choice in 26.3. -/
theorem general_reserve {s z q K a : Nat} {name : Name}
    (named : A.Names δ s z name)
    (elapsed : A.chart.step s a = q)
    (room : A.clock δ q + 100*(K*δ) + 2000*δ < A.clock δ z) :
    a < name.count ∧ K ≤ name.count-a ∧
    A.Names δ q z ⟨name.count-a,name.index⟩ := by
  have past := named.maxCost
  have lt : a < name.count := by
    by_cases h : name.count ≤ a
    · have := A.ordered δ (A.chart.order_time h s)
      rw [elapsed] at this
      omega
    · omega
  have same : A.chart.step q (name.count-a) = A.chart.step s name.count := by
    rw [←elapsed,←A.chart.step_add,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  have l : A.chart.step q (name.count-a) < A.bound := by rw [same]; exact named.reference_live
  have bound := h.interval_high_live l
  rw [same] at bound
  have k : K ≤ name.count - a := Nat.le_of_mul_le_mul_right (by omega) h.pos
  refine ⟨lt,k,named.alive,named.isSite,?_,?_,?_,?_⟩ <;> simp only [same]
  · exact named.before
  · exact named.minCost
  · exact named.maxCost
  · exact named.ordinal

/-- A site just after the minimum cost gives a low count within its
cap even if the cap misses the end entirely. -/
theorem open_ordinary {s q m M : Nat} (live : q < A.bound) (site : A.site q)
    (far : A.clock δ s + 100*((m+1)*δ) + 3000*δ < A.clock δ q)
    (terminal : A.Fewer s M A.bound) :
    ∃ n, A.Names δ s q n ∧ m ≤ n.count ∧ n.count < M := by
  apply h.low live site far
  rw [A.fewer_iff (Nat.le_of_lt live)]
  exact Nat.le_trans (Nat.le_of_lt live) ((A.fewer_iff (Nat.le_refl A.bound)).mp terminal)

end Measured
end GSH.Recall.Line
