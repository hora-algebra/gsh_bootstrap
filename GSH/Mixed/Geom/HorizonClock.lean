module

public import GSH.Mixed.Geom.HorizonOffset
public import GSH.Mixed.RoadAim

@[expose] public section

/-! An alignment of sites relative to two live boundaries.
The charged duration and every name ordinal at positive offset
depend only on this alignment. No clock was restarted before
these visits and no assumption is made on earlier costs. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Recall
open scoped Classical
noncomputable section
variable {P Q : Line} {i j q q' k k' r r' m n δ a a' x x' : Nat}


structure SiteAlignment (P Q : Line) (r r' : Nat) : Prop where
  live : r≤P.bound
  other : r'≤Q.bound
  stop : P.bound+r'=Q.bound+r
  sites : ∀ i, P.site (r+i)=Q.site (r'+i)

namespace SiteAlignment
variable (h : SiteAlignment P Q r r')
include h

theorem ticks (δ i : Nat) : P.tick δ (r+i)=Q.tick δ (r'+i) := by
  rw [Line.tick_suffix h.live,Line.tick_suffix h.other,Line.tick,Line.tick]
  have site : (P.suffix r).site=(Q.suffix r').site := funext h.sites
  have stop : (P.suffix r).bound=(Q.suffix r').bound := by
    have := h.stop
    change P.bound-r=Q.bound-r'
    omega
  unfold Line.pick
  rw [site,stop]

theorem duration (δ i : Nat) :
    P.clock δ (r+i)+Q.clock δ r'=Q.clock δ (r'+i)+P.clock δ r := by
  induction i with
  | zero => exact Nat.add_comm _ _
  | succ i ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,Line.clock_succ,Line.clock_succ,h.ticks]
    omega

theorem rank (pos : 0<δ) (i j : Nat) :
    P.rank δ (P.clock δ (r+i)+1000*δ) (r+j)=
      Q.rank δ (Q.clock δ (r'+i)+1000*δ) (r'+j) := by
  induction j with
  | zero =>
    have := P.ordered δ (Nat.le_add_right r i)
    have := Q.ordered δ (Nat.le_add_right r' i)
    rw [Nat.add_zero,Nat.add_zero,Line.rank_past (by omega),Line.rank_past (by omega)]
  | succ j ih =>
    have := h.duration δ i
    have := h.duration δ j
    have cmp : P.clock δ (r+i)+1000*δ≤P.clock δ (r+j) ↔
        Q.clock δ (r'+i)+1000*δ≤Q.clock δ (r'+j) := by omega
    rw [←Nat.add_assoc r j,←Nat.add_assoc r' j,Line.rank_succ,Line.rank_succ,ih,h.sites]
    simp only [cmp]

theorem name (pos : 0<δ) (le : r≤P.chart.step k n)
    (date : P.chart.step k n+r'=Q.chart.step k' n+r)
    (eq : x+r'=x'+r) (name : P.Names δ k x ⟨n,m⟩) :
    Q.Names δ k' x' ⟨n,m⟩ := by
  have late : P.chart.step k n<x := name.before
  have := h.stop
  have := name.alive
  obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans le (Nat.le_of_lt late))
  have d : Q.chart.step k' n=r'+z := by omega
  have f : x'=r'+y := by omega
  have hit := h.sites y
  have dur := h.duration δ y
  have dif := h.duration δ z
  have lo : P.clock δ (P.chart.step k n)+1000*δ≤P.clock δ (r+y) := name.minCost
  have hi : P.clock δ (r+y)≤P.clock δ (P.chart.step k n)+2000*δ := name.maxCost
  rw [e] at lo hi
  rw [f]
  refine ⟨by omega,hit.symm.trans name.isSite,?_,?_,?_,?_⟩
  · change Q.chart.step k' n<_
    omega
  · change Q.clock δ (Q.chart.step k' n)+1000*δ≤_
    rw [d]
    omega
  · change _≤Q.clock δ (Q.chart.step k' n)+2000*δ
    rw [d]
    omega
  · change m=Q.rank δ (Q.clock δ (Q.chart.step k' n)+1000*δ) (r'+y)+1
    rw [d,←h.rank pos,←e]
    exact name.ordinal

end SiteAlignment
end
end GSH.Mixed.Cold

