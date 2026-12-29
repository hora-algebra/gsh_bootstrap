module

public import GSH.Mixed.Core.Resolved

@[expose] public section

/-!
Targets from a shared right suffix on two different lines.
Rank tests at and after a mature reference use no earlier absolute
counters. The sites before the uncertainty collar may even differ.
-/
set_option autoImplicit false
namespace GSH.Recall.Line
variable {P Q : Line} {s x y δ g n h a z : Nat}

theorem Measured.second (metric : P.Measured δ g)
    (order : s ≤ a) (enough : 2 ≤ n) (live : P.chart.step a n < P.bound) :
    P.theta s ≤ P.chart.step a n := by
  have earlier : P.chart.step a 2 ≤ P.chart.step a n := P.chart.order_time enough _
  have before : P.next a < P.bound :=
    Nat.lt_trans (P.chart.strict_time (show 1 < 2 by omega) a) (Nat.lt_of_le_of_lt earlier live)
  have second : P.next (P.next a) < P.bound := Nat.lt_of_le_of_lt earlier live
  have gap : P.next a+5*δ ≤ P.chart.step a 2 := metric.steps_long (P.next_site before) second
  have := P.next_adv a
  have := metric.front s
  omega

namespace Common
variable (k : P.Common Q s)
include k

/-- h is the lower threshold relative to x. Positive h needs
no hypothesis that x is a site, while zero h uses exactly that
site for exclusion of earlier ties. -/
theorem inside_rank (m : P.Measured δ g) (m' : Q.Measured δ g)
    (past : P.theta s ≤ x) (live : x < P.bound) (use : 0<h ∨ P.site x)
    (later : y ≤ P.bound) :
    P.rank δ (P.clock δ x+h) y = Q.rank δ (Q.clock δ x+h) y := by
  have room : x < Q.bound := by rw [←k.stop]; exact live
  induction y with
  | zero => rfl
  | succ i ih =>
    have small : i < P.bound := later
    rw [rank_succ,rank_succ,ih (by omega)]
    by_cases lo : x ≤ i
    · have e := k.later_clock (δ:=δ) past lo
      rw [k.tail i (by omega) small]
      have eq : P.clock δ x+h ≤ P.clock δ i ↔ Q.clock δ x+h ≤ Q.clock δ i := by omega
      simp only [eq]
    · have none : ¬ (P.site i ∧ P.clock δ x+h ≤ P.clock δ i) := by
        rintro ⟨ok,hit⟩
        have := P.ordered δ (show i ≤ x by omega)
        rcases use with pos|site
        · omega
        · have := m.gap (by omega) live ok site
          have := m.positive
          omega
      have none' : ¬ (Q.site i ∧ Q.clock δ x+h ≤ Q.clock δ i) := by
        rintro ⟨ok,hit⟩
        have := Q.ordered δ (show i ≤ x by omega)
        rcases use with pos|site
        · omega
        · have := m'.gap (by omega) room ok ((k.tail _ past live).symm.trans site)
          have := m'.positive
          omega
      rw [ite_eq_right none,ite_eq_right none']

theorem visible (past : P.theta s ≤ x) (old : P.Visible δ x y) :
    Q.Visible δ x y := by
  have e := k.later_clock (δ:=δ) past old.after
  exact ⟨by rw [←k.stop]; exact old.live,(k.tail _ (Nat.le_trans past old.after) old.live).symm.trans
    old.valid,old.after,by have := old.close; omega⟩

theorem slot (m : P.Measured δ g) (m' : Q.Measured δ g)
    (past : P.theta s ≤ x) (site : P.site x) (old : P.Visible δ x y) :
    P.slot δ x y = Q.slot δ x y := by
  have e := k.inside_rank m m' (h:=0) past (Nat.lt_of_le_of_lt old.after old.live)
    (Or.inr site) (Nat.le_of_lt old.live)
  simpa [Line.slot] using congrArg Nat.succ e

theorem name {name : Name} (m : P.Measured δ g) (m' : Q.Measured δ g)
    (after : s ≤ a) (count : 2 ≤ name.count)
    (ok : P.Names δ a z name) : Q.Names δ a z name := by
  have far := m.second after count ok.reference_live
  have same := k.orbit after name.count
  have c := k.later_clock (δ:=δ) far (Nat.le_of_lt ok.before)
  have rank := k.inside_rank m m' (h:=1000*δ) far ok.reference_live
    (Or.inl (by have := m.pos; omega)) (Nat.le_of_lt ok.alive)
  refine ⟨by rw [←k.stop]; exact ok.alive,
    (k.tail _ (Nat.le_trans far (Nat.le_of_lt ok.before)) ok.alive).symm.trans ok.isSite,
    by rw [←same]; exact ok.before,?_,?_,?_⟩
  · rw [←same]
    have := ok.minCost
    omega
  · rw [←same]
    have := ok.maxCost
    omega
  · rw [←same,←rank,ok.ordinal]

theorem carried {name : Name} {K : Nat} (m : P.Measured δ g) (m' : Q.Measured δ g)
    (after : s ≤ y) (minimum : 2 ≤ K)
    (ok : P.Names δ a z name) (elapsed : P.chart.step a n = y)
    (room : P.clock δ y+100*(K*δ)+2000*δ < P.clock δ z) :
    K ≤ name.count-n ∧ Q.Names δ y z ⟨name.count-n,name.index⟩ := by
  obtain ⟨_,enough,paid⟩ := m.general_reserve ok elapsed room
  exact ⟨enough,k.name m m' after (Nat.le_trans minimum enough) paid⟩

end Common
end GSH.Recall.Line
