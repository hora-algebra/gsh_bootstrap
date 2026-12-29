module

public import GSH.Mixed.PacketSpec
public import GSH.Mixed.Core.Resolved

@[expose] public section

/-!
One-based names on a finite ordinary orbit and their finite
physical presentation. A missing V post counts no visits before
a terminal. The terminal cap always refers to the original post.
-/
set_option autoImplicit false
namespace GSH.Pay.Goal
open GSH.Recall
variable {A : Line} {δ start x y : Nat} {request : Goal}

/-- The fourth argument is the presence of an actual final seal.
The output position of that seal is represented by the ordered
end of the line for the tests here. -/
def points (A : Line) (δ start : Nat) (closing : Prop) (x : Nat) : Goal → Prop
  | .orbit n => x<A.bound ∧ A.site start ∧ A.chart.step start n=x
  | .general n k => A.site start ∧ A.Names δ start x ⟨n,k⟩
  | .terminal => x=A.bound ∧ closing

theorem unique {closing : Prop}
    (a : points A δ start closing x request)
    (b : points A δ start closing y request) : x=y := by
  cases request with
  | orbit n => exact a.2.2.symm.trans b.2.2
  | general n k => exact a.2.unique b.2
  | terminal => exact a.1.trans b.1.symm

def VTarget (A : Line) (L : Limits) (δ start : Nat)
    (closing : Prop) (x : Nat) (request : Goal) : Prop :=
  points A δ start closing x request ∧ A.Fewer start L.d x

end GSH.Pay.Goal

namespace GSH.Mixed.PacketSpec
open GSH.Recall GSH.Pay
open scoped Classical
noncomputable section
variable {p : Param} {M V : Type} {A : Line} {δ g s q a x k n m : Nat}

def HName.goal (o : HName p) : Goal :=
  match o.rank with
  | none => .orbit o.count
  | some r => .general o.count (r.val+1)

def VName.goal (o : VName p) : Goal :=
  match o.rank with
  | none => .orbit o.count
  | some r => .general o.count (r.val+1)

def LowPlan.goal (o : LowPlan p M V) : Goal :=
  match o.target with
  | none => .terminal
  | some name => name.goal

def HName.fresh (o : HName p) := (p.L.H+1)/2 ≤ o.count.val

def LowPlan.fresh (m : Nat) (o : LowPlan p M V) :=
  ∀ name, o.target=some name → m ≤ name.count.val

def code (p : Param) (n : Nat) : Rank p := ⟨(n-1)%p.B,Nat.mod_lt _ p.ranks⟩
def key (p : Param) (A : Line) (δ a s : Nat) : Rank p := code p (A.slot δ a s)

theorem code_exact (lo : 1≤n) (hi : n≤p.B) : (code p n).val+1=n := by
  unfold code
  dsimp
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

structure Ranks (p : Param) (δ g : Nat) : Prop where
  first : (301*δ)/g+2 ≤ p.B
  target : (2001*δ)/g+2 ≤ p.B

theorem key_value (h : Ranks p δ g) (M : A.Measured δ g) (f : A.Visible δ a s) :
    (key p A δ a s).val+1=A.slot δ a s :=
  code_exact (f.rank_bounds M).1 (Nat.le_trans (f.rank_bounds M).2 h.first)

theorem key_unique (h : Ranks p δ g) (M : A.Measured δ g) (f : A.Visible δ a s)
    (f' : A.Visible δ a x) (equal : key p A δ a s=key p A δ a x) : s=x := by
  apply f.unique f'
  rw [←key_value h M f,←key_value h M f',equal]

def HName.default (p : Param) : HName p := ⟨⟨0,Nat.zero_lt_succ _⟩,none⟩

theorem options (bounds : Ranks p δ g) (metric : A.Measured δ g)
    (P : Nat → HName p → Prop)
    (offer : ∀ s, A.Visible δ a s → ∃ o, P s o) :
    ∃ table : Rank p → HName p, ∀ s, A.Visible δ a s → P s (table (key p A δ a s)) := by
  have one (r : Rank p) : ∃ o, ∀ s, A.Visible δ a s → key p A δ a s=r → P s o := by
    by_cases occupies : ∃ s, A.Visible δ a s ∧ key p A δ a s=r
    · obtain ⟨s,view,eq⟩ := occupies
      obtain ⟨o,ok⟩ := offer s view
      refine ⟨o,?_⟩
      intro t shown hit
      rw [key_unique bounds metric shown view (hit.trans eq.symm)]
      exact ok
    · exact ⟨HName.default p,fun s view hit => False.elim (occupies ⟨s,view,hit⟩)⟩
  exact ⟨fun r => (one r).choose,fun s view => (one _).choose_spec s view rfl⟩

def HName.applies (A : Line) (δ s q : Nat) (v : HName p) :=
  v.fresh ∧ Goal.points A δ s False q v.goal

theorem high_general (bounds : Ranks p δ g) (metric : A.Measured δ g)
    (long : 100 ≤ p.L.H)
    (early : x≤a) (front : A.clock δ a ≤ A.clock δ x + 200*δ)
    (live : q<A.bound)
    (lo : A.clock δ x+100*(p.L.H*δ) ≤ A.clock δ q)
    (hi : A.clock δ q ≤ A.clock δ x+110*(p.L.H*δ))
    (site : A.site q) :
    ∃ table : Rank p → HName p, ∀ s, A.Visible δ a s →
      (table (key p A δ a s)).rank.isSome ∧
      (table (key p A δ a s)).applies A δ s q := by
  apply options bounds metric (fun u n => n.rank.isSome ∧ n.applies A δ u q)
  intro u v
  have := v.close
  obtain ⟨name,actual,minCount,maxCount⟩ :=
    metric.high long v.valid (Nat.le_trans early v.after) (by omega) live site lo hi
  obtain ⟨lower,upper⟩ := actual.rank_bounds metric
  have slot := code_exact lower (Nat.le_trans upper bounds.target)
  refine ⟨⟨⟨name.count,by omega⟩,some (code p name.index)⟩,rfl,minCount,?_⟩
  simp only [HName.goal,Goal.points,slot]
  exact ⟨v.valid,actual⟩

theorem high_orbit (bounds : Ranks p δ g) (metric : A.Measured δ g)
    (long : 100 ≤ p.L.H)
    (early : x≤a) (front : A.clock δ a ≤ A.clock δ x + 200*δ)
    (live : q<A.bound)
    (lo : A.clock δ x+100*(p.L.H*δ) ≤ A.clock δ q)
    (hi : A.clock δ q ≤ A.clock δ x+110*(p.L.H*δ))
    (onOrbit : ∀ s, A.Visible δ a s → ∃ n, A.chart.step s n=q) :
    ∃ table : Rank p → HName p, ∀ s, A.Visible δ a s →
      (table (key p A δ a s)).rank=none ∧
      (table (key p A δ a s)).applies A δ s q := by
  apply options bounds metric (fun u n => n.rank=none ∧ n.applies A δ u q)
  intro u v
  have := v.close
  obtain ⟨n,hit⟩ := onOrbit u v
  obtain ⟨lower,upper⟩ := metric.high_orbit long v.valid
    (Nat.le_trans early v.after) (by omega) live lo hi hit
  exact ⟨⟨⟨n,by omega⟩,none⟩,rfl,lower,live,v.valid,hit⟩

def VName.applies (A : Line) (δ s q m : Nat) (v : VName p) :=
  m ≤ v.count.val ∧ v.goal.VTarget A p.L δ s False q

theorem low_general (bounds : Ranks p δ g) (metric : A.Measured δ g)
    (post : A.site s) (live : q<A.bound) (site : A.site q)
    (far : A.clock δ s+100*((m+1)*δ)+3000*δ < A.clock δ q)
    (cap : A.Fewer s p.L.d q) :
    ∃ v : VName p, v.rank.isSome ∧ v.applies A δ s q m := by
  obtain ⟨name,actual,minCount,maxCount⟩ := metric.low live site far cap
  obtain ⟨lower,upper⟩ := actual.rank_bounds metric
  have slot := code_exact lower (Nat.le_trans upper bounds.target)
  refine ⟨⟨⟨name.count,by omega⟩,some (code p name.index)⟩,rfl,minCount,?_,cap⟩
  simp only [VName.goal,Goal.points,slot]
  exact ⟨post,actual⟩

theorem low_orbit (metric : A.Measured δ g)
    (post : A.site s) (live : q<A.bound)
    (far : A.clock δ s+100*(m*δ) ≤ A.clock δ q)
    (cap : A.Fewer s p.L.d q) (onOrbit : A.chart.step s n=q) :
    ∃ v : VName p, v.rank=none ∧ v.applies A δ s q m := by
  obtain ⟨lower,upper⟩ := metric.low_orbit live far cap onOrbit
  exact ⟨⟨⟨n,by omega⟩,none⟩,rfl,lower,⟨live,post,onOrbit⟩,cap⟩

theorem terminal {closing : Prop} :
    Goal.VTarget A p.L δ s closing q .terminal ↔
      q=A.bound ∧ closing ∧ A.Fewer s p.L.d A.bound := by
  constructor
  · rintro ⟨⟨rfl,sealPresent⟩,cap⟩
    exact ⟨rfl,sealPresent,cap⟩
  · rintro ⟨rfl,sealPresent,cap⟩
    exact ⟨⟨rfl,sealPresent⟩,cap⟩
end
end GSH.Mixed.PacketSpec
