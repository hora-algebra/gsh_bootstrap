module

public import GSH.Mixed.Geom.SuffixRank

@[expose] public section

/-!
A right sees the whole list, even with an unknown compulsory
bit at its first entry. The rank comparison includes that first
entry directly; no minimum reference delay is needed.
-/
set_option autoImplicit false
namespace GSH.Recall.Line.Right
open scoped Classical
noncomputable section
variable {P Q : Line} {t x y z δ g k n : Nat}
variable (same : P.Right Q t)
include same

theorem after (early : t≤x) : P.pick x = Q.pick x := by
  unfold pick
  rw [←same.stop]
  exact search_change (fun i lo => same.read i (by omega))

theorem clocks (past : t≤x) (order : x≤y) :
    P.clock δ y + Q.clock δ x = Q.clock δ y + P.clock δ x := by
  induction order with
  | refl => exact Nat.add_comm _ _
  | @step y prev ih =>
    have m : P.tick δ y = Q.tick δ y := by
      rw [tick,tick,same.after (Nat.le_trans past prev),same.stop]
    rw [clock_succ,clock_succ,m]
    omega

theorem visible (v : P.Visible δ (P.pick t) x) :
    Q.Visible δ (Q.pick t) x := by
  have early := v.after
  have live := v.live
  have low : min t P.bound ≤ P.pick t := (GSH.Recall.search _ _ _).lower
  have eq := same.after (Nat.le_refl _)
  have e := same.clocks (δ:=δ) (by omega) early
  rw [←eq]
  exact ⟨by rw [←same.stop]; exact live,(same.read x (by omega) live).symm.trans v.valid,
    early,by have := v.close; omega⟩

theorem ranks (a : P.Measured δ g) (b : Q.Measured δ g)
    (past : t≤x) (live : x<P.bound) (ok : 0<k ∨ P.site x) (endAt : y≤P.bound) :
    P.rank δ (P.clock δ x+k) y = Q.rank δ (Q.clock δ x+k) y := by
  have right : x<Q.bound := by rw [←same.stop]; exact live
  induction y with
  | zero => rfl
  | succ y ih =>
    have inside : y<P.bound := endAt
    rw [rank_succ,rank_succ,ih (by omega)]
    by_cases earlier : x≤y
    · have e := same.clocks (δ:=δ) past earlier
      have tests : P.clock δ x+k ≤ P.clock δ y ↔ Q.clock δ x+k ≤ Q.clock δ y := by omega
      rw [same.read y (by omega) inside]
      simp only [tests]
    · have l : ¬ (P.site y ∧ P.clock δ x+k ≤ P.clock δ y) := by
        rintro ⟨fy,h⟩
        have := P.ordered δ (show y≤x by omega)
        rcases ok with p|fx
        · omega
        · have := a.gap (by omega) live fy fx
          have := a.positive
          omega
      have r : ¬ (Q.site y ∧ Q.clock δ x+k ≤ Q.clock δ y) := by
        rintro ⟨fy,h⟩
        have := Q.ordered δ (show y≤x by omega)
        rcases ok with p|fx
        · omega
        · have := b.gap (by omega) right fy ((same.read x past live).symm.trans fx)
          have := b.positive
          omega
      rw [ite_eq_right l,ite_eq_right r]

theorem ordinal (a : P.Measured δ g) (b : Q.Measured δ g)
    (v : P.Visible δ (P.pick t) x) :
    P.slot δ (P.pick t) x = Q.slot δ (Q.pick t) x := by
  have after := v.after
  have endAt := v.live
  have h : GSH.Recall.IsFirst P.site P.bound t (P.pick t) := GSH.Recall.search _ _ _
  have := h.lower
  have live : P.pick t < P.bound := by omega
  have e := same.ranks a b (x:=P.pick t) (k:=0) (by omega) live (Or.inr (h.yes live))
    (Nat.le_of_lt endAt)
  rw [←same.after (Nat.le_refl t)]
  exact congrArg Nat.succ e

theorem basis (v : P.Visible δ (P.pick t) x) : P.Common Q (P.pick t) :=
  (same.list (Nat.lt_of_le_of_lt v.after v.live)).2

theorem orbit (v : P.Visible δ (P.pick t) x) (n : Nat) :
    P.chart.step x n = Q.chart.step x n :=
  (same.basis v).orbit v.after n

theorem names (a : P.Measured δ g) (b : Q.Measured δ g)
    (v : P.Visible δ (P.pick t) x) {r : Name} (ok : P.Names δ x y r) :
    Q.Names δ x y r := by
  have early := v.after
  have live := v.live
  have low : min t P.bound ≤ P.pick t := (GSH.Recall.search _ _ _).lower
  have before := ok.before
  have past : t ≤ P.chart.step x r.count := by
    have i : x ≤ P.chart.step x r.count := P.chart.order_time (m:=0) (Nat.zero_le _) x
    omega
  have e := same.clocks (δ:=δ) past (Nat.le_of_lt before)
  have rr := same.ranks a b (k:=1000*δ) past ok.reference_live (Or.inl (by have := a.pos; omega))
    (Nat.le_of_lt ok.alive)
  have sameOrbit := same.orbit v r.count
  refine ⟨by rw [←same.stop]; exact ok.alive,
    (same.read y (by omega) ok.alive).symm.trans ok.isSite,?_,?_,?_,?_⟩
  · rw [←sameOrbit]; exact before
  · rw [←sameOrbit]; have := ok.minCost; omega
  · rw [←sameOrbit]; have := ok.maxCost; omega
  · rw [←sameOrbit,←rr,ok.ordinal]

end
end GSH.Recall.Line.Right
