module

public import GSH.Mixed.Core.ClockPast
public import GSH.Mixed.Core.Naming

@[expose] public section

/-!
Testing target and first-rank designations through a real site.
Earlier opening data and episode opponents are outside this file.
A common past permits completely unrelated future tables and stops.
-/
set_option autoImplicit false
namespace GSH.Recall.Line
variable {P Q : Line} {x i j y z T δ n : Nat}

theorem Exposed.symm (h : P.Exposed Q x) : Q.Exposed P x :=
  ⟨h.other,h.live,fun i a => (h.same i a).symm,fun i a => (h.post i a).symm,
    fun i => by have b := h.theta i; unfold Seen at *; omega,h.delay.symm⟩

namespace Exposed
variable (h : P.Exposed Q x)
include h

theorem clock (now : P.site x) (early : i ≤ x) : P.clock δ i = Q.clock δ i := by
  have e := P.causal δ (Nat.zero_le _) h.live h.other now (fun _ _ a => h.same _ a)
  have r := P.causal δ early h.live h.other now (fun _ _ a => h.same _ a)
  rw [clock_zero,clock_zero] at e
  omega

theorem rank (now : P.site x) (early : i ≤ x) : P.rank δ T i = Q.rank δ T i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lo : i ≤ x := by omega
    rw [rank_succ,rank_succ,h.same i lo,h.clock now lo,ih lo]

theorem visible (now : P.site x) (early : j ≤ x) :
    P.Visible δ i j ↔ Q.Visible δ i j := by
  by_cases out : j < i
  · exact ⟨fun a => False.elim (Nat.not_le_of_gt out a.after),
      fun b => False.elim (Nat.not_le_of_gt out b.after)⟩
  have lo : i ≤ x := by omega
  constructor
  · intro a
    exact ⟨Nat.lt_of_le_of_lt early h.other,(h.same j early).symm.trans a.valid,
      a.after,by rw [← h.clock now early,← h.clock now lo]; exact a.close⟩
  · intro b
    exact ⟨Nat.lt_of_le_of_lt early h.live,(h.same j early).trans b.valid,
      b.after,by rw [h.clock now early,h.clock now lo]; exact b.close⟩

theorem slot (now : P.site x) (prior : i ≤ x) (early : j ≤ x) :
    P.slot δ i j = Q.slot δ i j := by
  unfold Line.slot
  rw [h.rank now early,h.clock now prior]

theorem before (early : y ≤ x) :
    (P.chart.step i n < y ↔ Q.chart.step i n < y) := by
  have seen := h.orbit (i:=i) (j:=i) (Or.inl rfl) n
  unfold Seen at seen
  omega

theorem orbit_hit (early : y ≤ x) :
    (P.chart.step i n = y ↔ Q.chart.step i n = y) := by
  have seen := h.orbit (i:=i) (j:=i) (Or.inl rfl) n
  unfold Seen at seen
  omega

theorem cap (early : y ≤ x) : (P.Fewer i n y ↔ Q.Fewer i n y) := by
  rw [P.fewer_iff (Nat.le_trans early (Nat.le_of_lt h.live)),
      Q.fewer_iff (Nat.le_trans early (Nat.le_of_lt h.other))]
  have e := h.before (i:=i) (n:=n) early
  omega

theorem transferName {m : Name} (now : P.site x) (early : y ≤ x)
    (good : P.Names δ i y m) : Q.Names δ i y m := by
  have e := (h.orbit (i:=i) (j:=i) (Or.inl rfl) m.count).eq (by have := good.before; omega)
  have ref := Nat.le_trans (Nat.le_of_lt good.before) early
  refine ⟨Nat.lt_of_le_of_lt early h.other,(h.same _ early).symm.trans good.isSite,
    (h.before early).mp good.before,?_,?_,?_⟩
  · rw [← e,← h.clock now ref,← h.clock now early]
    exact good.minCost
  · rw [← e,← h.clock now ref,← h.clock now early]
    exact good.maxCost
  · rw [← e,← h.clock now ref,← h.rank now early]
    exact good.ordinal

theorem names {m : Name} (now : P.site x) (early : y ≤ x) :
    (P.Names δ i y m ↔ Q.Names δ i y m) :=
  ⟨h.transferName now early,h.symm.transferName ((h.same _ (Nat.le_refl _)).symm.trans now) early⟩

/-- The option for the actual first rank is independent of every
other option in the packet. The output of a partial read can carry the
query until that counting site is present. -/
theorem option {d : Nat} {table table' : Nat → Name}
    (now : P.site x) (passed : z ≤ x) (early : y ≤ x)
    (slot : P.Visible δ i z)
    (one : table (P.slot δ i z) = table' (P.slot δ i z)) :
    (P.Names δ z y (table (P.slot δ i z)) ∧ P.Fewer j d y ↔
      Q.Names δ z y (table' (Q.slot δ i z)) ∧ Q.Fewer j d y) := by
  rw [one,←h.slot now (Nat.le_trans slot.after passed) passed,h.names now early,h.cap early]

end Exposed
end GSH.Recall.Line
