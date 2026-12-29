module

public import GSH.Mixed.Geom.HighJoin

@[expose] public section

/-!
Near-edge refinements of the exterior bound. A neighboring
power can begin just before the inspected strip, or end just
after it. The estimate discards only the necessary partial
copies and therefore works even at very small periods.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b m n k : Nat}

namespace Bare
variable (bare : Bare R w a b m) (yes : F.Yes R w L) (pos : 0<L)
include bare yes pos

theorem near_start (near : a≤F.start R+k)
    (margin : max a (F.start R)+g.d+m*g.d≤b) :
    F.count R<m+k := by
  let p : Prior := ⟨a,none⟩
  have entry := yes.entry_le (p:=p) (i:=k)
  have et : F.entry R p ≤ k := entry.mpr (by
    change a≤F.pos R k
    unfold Run.pos
    have := Nat.le_mul_of_pos_right k yes.positive
    omega)
  have here := yes.out_le_input (p:=p)
  have within : F.input R p≤max a (F.start R)+g.d := by
    by_cases e : a≤F.start R
    · rw [Run.input,yes.first_input e,F.pos_zero]
      omega
    · have := yes.offset
      have := yes.small
      have := yes.ceiling (p:=p) (by unfold p;dsimp;omega)
      change F.input R p < a+F.q at this
      omega
  apply Nat.lt_of_not_ge
  intro many
  apply bare.aligned yes pos (i:=F.entry R p) (by omega) here
  rw [F.pos_add]
  unfold Run.input at within
  have := Nat.mul_le_mul_left m yes.small
  omega

theorem near_end (near : F.stop R≤b+k)
    (margin : a+g.d+m*g.d≤min b (F.stop R)) :
    F.count R<m+k := by
  by_cases last : F.stop R≤b
  · have := bare.ends yes pos last (by omega)
    omega
  let p : Prior := ⟨b,none⟩
  let i := F.entry R p
  have ceil := yes.out_le_input (p:=p)
  change b≤F.pos R i at ceil
  have short : F.pos R (i-1)≤b ∨ i=0 := by
    by_cases zero : i=0
    · exact Or.inr zero
    left
    apply Nat.le_of_not_gt
    intro opp
    have le := yes.entry_le (p:=p) (i:=i-1) |>.mpr (Nat.le_of_lt opp)
    change i≤i-1 at le
    omega
  let j := if F.pos R i=b then i else i-1
  apply Nat.lt_of_not_ge
  intro many
  have first : F.start R≤b := by
    have gap := Nat.mul_le_mul_right F.q many
    rw [Nat.add_mul] at gap
    have := Nat.le_mul_of_pos_right k yes.positive
    unfold Run.stop Run.pos at near
    omega
  have e : F.pos R j≤b ∧ b≤F.pos R j+F.q := by
    unfold j
    split
    next e => omega
    next e =>
      have nonzero : i≠0 := by
        intro z
        rw [z,F.pos_zero] at ceil e
        omega
      have one := F.pos_add R (i-1) 1
      rw [Nat.one_mul,Nat.sub_add_cancel (by omega)] at one
      omega
  have bound : j≤F.count R := yes.pos_le.mp (Nat.le_trans e.1 (show b≤F.stop R by omega))
  have past : m≤j := by
    have := F.pos_diff R bound
    change F.stop R=F.pos R j+_ at this
    have := Nat.le_mul_of_pos_right (F.count R-j) yes.positive
    by_cases ok : m≤j
    · exact ok
    have long : F.count R-j≥k+1 := by omega
    have r := Nat.mul_le_mul_right F.q long
    rw [Nat.add_mul,Nat.one_mul] at r
    have := Nat.le_mul_of_pos_right k yes.positive
    have strict : b<F.pos R j+F.q := by
      unfold j
      split
      next eq => have := yes.positive;omega
      next eq =>
        have one := F.pos_add R (i-1) 1
        have nonzero : i≠0 := by intro z;rw [z,F.pos_zero] at eq ceil;omega
        rw [Nat.one_mul,Nat.sub_add_cancel (by omega)] at one
        omega
    omega
  have right := F.pos_add R (j-m) m
  rw [Nat.sub_add_cancel past] at right
  have := Nat.mul_le_mul_left m yes.small
  have := yes.small
  exact bare.aligned yes pos (i:=j-m) (by omega) (by omega)
    (by rw [Nat.sub_add_cancel past];omega)

end Bare
end
end GSH.Mixed.Geom
