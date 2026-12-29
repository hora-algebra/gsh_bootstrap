module

public import GSH.Mixed.Geom.RangeNames

@[expose] public section

/-! Bracket a cost in any marked continuation before the cap.
Every step is no longer than the corresponding ordinary step,
without any lower bound on the distances between general hits. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Dossier
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
open Journal
variable {α M Y : Type} {d δ g i j k m n x a q z y h cost : Nat}
  {P : Line} {v : Journal α M Y d}

namespace CorridorCost

def price (P : Line) (v : Journal α M Y d) (δ i : Nat) :=
  P.clock δ (Turn (route P v) i)

theorem mono (le : i≤j) : price P v δ i≤price P v δ j :=
  P.ordered δ ((route P v).chart.order_time le _)

theorem before (lt : price P v δ i<P.clock δ x) :
    Turn (route P v) i<x := by
  apply Nat.lt_of_not_ge
  intro later
  exact (Nat.not_le_of_gt lt) (P.ordered δ later)

theorem rank (lt : price P v δ i<P.clock δ x) (live : x<P.bound) :
    i<block (route P v) x :=
  (route P v).lt_label.mpr ⟨Nat.le_of_lt (before lt),Nat.lt_trans (before lt) live⟩

theorem step (m : P.Measured δ g) (live : Turn (route P v) i<P.bound) :
    price P v δ (i+1)≤price P v δ i+100*δ :=
  m.approach live (route_earlier live)

theorem span (m : P.Measured δ g) (live : x<P.bound)
    (low : price P v δ i≤cost)
    (high : cost+100*(k*δ)<P.clock δ x) :
    price P v δ (i+k)≤cost+100*(k*δ) := by
  induction k with
  | zero => simpa using low
  | succ k ih =>
    rw [Nat.succ_mul k δ] at high ⊢
    have a := ih (by omega)
    have b := step m (Nat.lt_trans (before (show price P v δ (i+k)<P.clock δ x by omega)) live)
    rw [←Nat.add_assoc]
    omega

theorem begin (P : Line) (v : Journal α M Y d) (δ : Nat) :
    price P v δ 0≤40*δ := by
  have e := P.wait_cost δ 0
  rw [Line.clock_zero,Nat.zero_add] at e
  exact e

theorem seek (m : P.Measured δ g) (v : Journal α M Y d)
    (live : x<P.bound) (high : cost≤P.clock δ x) (low : 40*δ<cost) :
    ∃ i, cost≤price P v δ i ∧ price P v δ i≤cost+100*δ := by
  have edge : x≤Turn (route P v) x := by
    have e := (route P v).chart.lower ((route P v).pick 0) x
    unfold Turn
    omega
  let test := fun i => decide (cost≤price P v δ i)
  let i := Recall.first test (x+1) 0
  have spec : IsFirst test (x+1) 0 i := search _ _ _
  have yes : cost≤price P v δ x := Nat.le_trans high (P.ordered δ edge)
  have stop := spec.least x (Nat.zero_le _) (Nat.lt_succ_self _) (decide_eq_true yes)
  have got : cost≤price P v δ i := of_decide_eq_true (spec.yes (by omega))
  have nz : 0<i := by
    apply Nat.pos_of_ne_zero
    intro bad
    rw [bad] at got
    have := begin P v δ
    omega
  have lo : price P v δ (i-1)<cost := by
    apply Nat.lt_of_not_ge
    intro bad
    have := spec.least (i-1) (Nat.zero_le _) (by omega) (decide_eq_true bad)
    omega
  have prior := Nat.lt_trans (before (Nat.lt_of_lt_of_le lo high)) live
  have e := step m prior
  rw [Nat.sub_add_cancel nz] at e
  exact ⟨i,got,by omega⟩

end CorridorCost
end
end GSH.Mixed.Cold.Dossier
