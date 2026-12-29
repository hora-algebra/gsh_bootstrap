module

public import GSH.Mixed.Geom.RangeFee

@[expose] public section

/-! A simultaneous interval of true visits with budget both for
large lower counts and an ordinary residual. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Dossier
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
open Journal
variable {α M Y : Type} {d δ g i j k m n x a q z y h cost : Nat}
  {P : Line} {v : Journal α M Y d}

namespace CorridorCost

theorem reserve (m : P.Measured δ g) (large : 5≤n)
    (live : P.chart.step a n<P.bound) :
    P.clock δ a+4*(n*δ)≤P.clock δ (P.chart.step a n) := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤n by omega)
  have ok := Nat.lt_of_le_of_lt (P.chart.order_time (Nat.le_add_right 1 y) a) live
  have monotone : P.clock δ a≤P.clock δ (P.chart.step a 1) :=
    P.ordered _ (P.chart.order_time (m:=0) (Nat.zero_le 1) a)
  rw [Chart.step_add] at live ⊢
  have e := m.interval_low (P.iterate_sites (by decide : 0<1) ok) live
  have := Nat.mul_le_mul_right δ (show 4≤y by omega)
  rw [Nat.add_mul 1 y,Nat.one_mul]
  omega

structure Band (P : Line) (v : Journal α M Y d) (δ a n i k : Nat) : Prop where
  live : P.chart.step a n<P.bound
  width : i+k<block (route P v) (P.chart.step a n)
  low : P.clock δ a+n*δ≤price P v δ i
  high : price P v δ (i+k)+n*δ<P.clock δ (P.chart.step a n)

theorem band (m : P.Measured δ g) (v : Journal α M Y d)
    (steps : 100*(k+1)≤n) (hist : 100*(h+1)≤n)
    (live : P.chart.step a n<P.bound) :
    ∃ i, h<i ∧ Band P v δ a n i k := by
  have size := Nat.mul_le_mul_right δ steps
  have width := Nat.mul_le_mul_right δ hist
  rw [Nat.mul_assoc 100,Nat.add_mul k 1,Nat.one_mul] at size
  rw [Nat.mul_assoc 100,Nat.add_mul h 1,Nat.one_mul] at width
  have := m.pos
  have cap := reserve m (by omega) live
  obtain ⟨i,left,right⟩ := seek m v live
    (show P.clock δ a+n*δ≤P.clock δ (P.chart.step a n) by omega) (by omega)
  have upper := span m live right (k:=k) (by omega)
  have fee : price P v δ (i+k)+n*δ<P.clock δ (P.chart.step a n) := by omega
  refine ⟨i,?_,live,rank (by omega : price P v δ (i+k)<P.clock δ _) live,left,fee⟩
  apply Nat.lt_of_not_ge
  intro first
  have u := span m live (begin P v δ) (k:=h) (by omega)
  have e : price P v δ i≤price P v δ (0+h) := mono (by omega)
  omega

end CorridorCost
end
end GSH.Mixed.Cold.Dossier
