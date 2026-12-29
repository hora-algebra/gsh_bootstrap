module

public import GSH.Mix.Causal
public import GSH.Mix.Distinguish

@[expose] public section

/-!
Angular readings on the constructed tiles. The extra position uses
mode one, so s is nondecreasing even there. Translation of a tile
translates s by the same number of letters.
-/

set_option autoImplicit false
namespace GSH.Mix.Tiles
open GSH.Mix.Angular GSH.Mix.Shift

def top (P : Int) (w : Grid) (x : Int) := (w x).start+P
def mode (P : Int) (w : Grid) (x : Int) := if x=top P w x then (1:Int) else 0
def distance (D P : Int) (w : Grid) (x : Int) :=
  top P w x-1-x + mode P w x*D
def anchor (D P : Int) (w : Grid) (x : Int) := x+distance D P w x

variable {D N P B x y a c α β b η : Int} {w v : Grid}

theorem mode_bit (P : Int) (w : Grid) (x : Int) : Bit (mode P w x) := by
  unfold mode Bit
  split <;> omega

theorem top_move (P : Int) (eq : v (x+a)=(w x).move a) :
    top P v (x+a)=top P w x+a := by
  simp [top,eq,Tile.move]
  omega

theorem mode_move (P : Int) (eq : v (x+a)=(w x).move a) :
    mode P v (x+a)=mode P w x := by
  unfold mode
  rw [top_move _ eq]
  split <;> split <;> omega

theorem distance_move (D P : Int) (eq : v (x+a)=(w x).move a) :
    distance D P v (x+a)=distance D P w x := by
  unfold distance
  rw [top_move _ eq,mode_move _ eq]
  omega

theorem anchor_move (D P : Int) (eq : v (x+a)=(w x).move a) :
    anchor D P v (x+a)=anchor D P w x+a := by
  unfold anchor
  rw [distance_move _ _ eq]
  omega

namespace Valid
variable (u : Valid (N*D) B w) (pos : 0<D)
include u pos

theorem size : D≤N*D := by
  have pn := u.pos
  have n : 0<N := by
    by_cases h : 0<N
    · exact h
    have := Int.mul_nonpos_of_nonpos_of_nonneg (show N≤0 by omega) (Int.le_of_lt pos)
    omega
  have := Int.mul_le_mul_of_nonneg_right (show 1≤N by omega) (Int.le_of_lt pos)
  omega

theorem distance_range (x : Int) : Ordinary (N*D) (distance D (N*D) w x) := by
  have n := u.size pos
  have range := u.bounds x
  unfold distance mode top Ordinary
  split
  · rw [Int.one_mul]
    omega
  · rw [Int.zero_mul]
    omega

def point (u : Valid (N*D) B w) (pos : 0<D) (x : Int) : Point D N where
  pos := x
  top := top (N*D) w x
  extra := mode (N*D) w x
  angle := distance D (N*D) w x / D
  digit := distance D (N*D) w x % D
  ok := by
    obtain ⟨t,r,e⟩ := (u.distance_range pos x).split pos
    refine ⟨r,t,mode_bit _ _ _,e,?_⟩
    intro bit
    unfold mode at bit
    split at bit <;> omega

theorem actual (x : Int) :
    Actual D N x (top (N*D) w x) (mode (N*D) w x)
      (u.point pos x).angle (u.point pos x).digit := (u.point pos x).ok

theorem scalar_formula (x : Int) :
    (u.point pos x).angle=max 0 ((top (N*D) w x-1-x)/D) ∧
    (u.point pos x).digit=(top (N*D) w x-1-x)%D := by
  have range := u.bounds x
  simp only [point,distance,mode]
  split
  · rename_i eq
    rw [show top (N*D) w x-1-x= -1 by omega,Int.one_mul,
      Int.add_emod_right,Int.add_ediv_of_dvd_right (Int.dvd_refl D),
      Int.ediv_self (Int.ne_of_gt pos)]
    have low : (-1 : Int)/D= -1 := by
      have eq : ((-1:Int)+D)/D=(-1:Int)/D+D/D := Int.add_ediv_of_dvd_right (Int.dvd_refl D)
      rw [Int.ediv_self (Int.ne_of_gt pos),Int.ediv_eq_zero_of_lt (by omega) (by omega)] at eq
      omega
    omega
  · rename_i eq
    rw [Int.zero_mul,Int.add_zero]
    have nonneg : 0≤top (N*D) w x-1-x := by unfold top at *;omega
    have := Int.ediv_nonneg nonneg (Int.le_of_lt pos)
    omega

theorem nondecreasing (le : x≤y) :
    anchor D (N*D) w x≤anchor D (N*D) w y := by
  by_cases eq : x=y
  · rw [eq];omega
  have order := u.before (show x<y by omega)
  have a := (mode_bit (N*D) w x).mul_range pos
  have b := (mode_bit (N*D) w y).mul_range pos
  by_cases same : (w x).start=(w y).start
  · have lo := u.bounds y
    unfold anchor distance mode top
    split <;> split <;> first | rw [Int.zero_mul,Int.one_mul]; omega | omega
  have advance := u.ordered (show (w x).start<(w y).start by omega)
  have := u.bit x
  have := u.size pos
  unfold Tile.finish at advance
  unfold anchor distance
  unfold top
  omega


theorem aligned (near : x+N*D<y+B ∧ y+N*D<x+B) :
    (u.point pos x).Aligned (u.point pos y) := by
  obtain ⟨k,e,eq,l,h⟩ := u.drift near
  refine ⟨k,e,?_,by omega,by omega⟩
  change top (N*D) w x-top (N*D) w y=_
  rw [Int.mul_assoc]
  unfold top
  omega

theorem exact (arms : Arms D x (top (N*D) w y) c η a b α β)
    (ordinary : Matches D N η a b α β)
    (extra : η=1 → (w y).extra=1) :
    top (N*D) w x=top (N*D) w y ∧
      mode (N*D) w x=η ∧ (u.point pos x).angle=a+b ∧
      (u.point pos x).digit=α+β ∧ anchor D (N*D) w x=c+b*D+β := by
  have rule : Covers D N x (top (N*D) w y) η → top (N*D) w x=top (N*D) w y := by
    intro h
    have actual : (w y).contains (N*D) x := by
      have := u.bit y
      have := u.pos
      unfold Tile.contains Tile.finish
      unfold Covers top at h
      rcases h with left | right
      · omega
      · have := extra right.1
        omega
    unfold top
    rw [u.same y x actual]
  obtain ⟨t,flags,e,f,_,z⟩ := agreement (u.actual pos x) arms ordinary rule
  refine ⟨t,flags,e,f,?_⟩
  have reading := (u.actual pos x).eq
  unfold anchor distance
  omega

theorem close_contact {d : Int} (sub : d∣D)
    (near : x+N*D<y+B ∧ y+N*D<x+B)
    (arms : Arms D x (top (N*D) w y) c η a b α β) :
    ∃ e k, -1≤e ∧ e≤1 ∧ -4≤k ∧ k≤4 ∧
      (u.point pos x).angle=(a+b+mode (N*D) w x-η+k)%N ∧
      (u.point pos x).digit-α=β+e-D*k ∧
      Carry.Close N (u.point pos x).angle (a+b) 6 ∧
      Carry.Close d ((u.point pos x).digit%d) (α+β) 1 := by
  obtain ⟨j,e,eq,l,h⟩ := u.drift near
  have move : top (N*D) w x-top (N*D) w y=(j*N)*D+e := by
    rw [Int.mul_assoc]
    unfold top
    omega
  exact ⟨e,_,l,h,contact (u.actual pos x) arms move l h sub⟩

theorem angle_move {j : Int} (same : w (x+j)=(w x).move j) :
    (u.point pos (x+j)).angle=(u.point pos x).angle ∧
    (u.point pos (x+j)).digit=(u.point pos x).digit ∧
    anchor D (N*D) w (x+j)=anchor D (N*D) w x+j := by
  simp only [point,distance_move D (N*D) same,anchor_move D (N*D) same,and_self]

end Valid
end GSH.Mix.Tiles
