module

public import GSH.Mixed.Geom.RangeFee

@[expose] public section

/-! Budget a complete sweep of visits strictly inside a charged
interval. The interval is measured on the unannotated line. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Dossier
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
open Journal
variable {α M Y : Type} {d δ g i j k m n x a q z y h cost : Nat}
  {P : Line} {v : Journal α M Y d}

def highWindow (H k : Nat) := 500+110*H+100*k

namespace CorridorCost

theorem high_margin (e : P.Measured δ g) (v : Journal α M Y d)
    (live : y<P.bound) (room : P.clock δ x+highWindow h k*δ<P.clock δ y) :
    ∃ a, 0<a ∧ a+k<count (route P v) ∧
      price P v δ 0+110*(h*δ)≤price P v δ a ∧
      P.clock δ x+110*(h*δ)<price P v δ a ∧
      price P v δ (a+k)<P.clock δ y := by
  let edge := P.clock δ x + 110*(h*δ) + 100*δ
  have := e.pos
  unfold highWindow at room
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 110,Nat.mul_assoc 100] at room
  obtain ⟨a,lo,hi⟩ := seek e v live (show edge≤P.clock δ y by unfold edge;omega)
    (by unfold edge;omega)
  have start := begin P v δ
  have cap := span e live hi (k:=k) (by unfold edge;omega)
  have late : price P v δ (a+k)<P.clock δ y :=
    Nat.lt_of_le_of_lt cap (by unfold edge;omega)
  have ok := Journal.live.mpr (Nat.lt_trans (before late) live)
  unfold edge at *
  refine ⟨a,?_,ok,by omega,by omega,late⟩
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero] at lo
  omega

theorem high_early (le : a≤q) (first : P.clock δ x+110*(h*δ)<price P v δ a)
    (band : price P v δ q≤price P v δ i+110*(h*δ)) :
    x<Turn (route P v) i := by
  apply Nat.lt_of_not_ge
  intro early
  have := mono (δ:=δ) (v:=v) (P:=P) le
  have : price P v δ i≤P.clock δ x := P.ordered δ early
  omega

end CorridorCost
end
end GSH.Mixed.Cold.Dossier

