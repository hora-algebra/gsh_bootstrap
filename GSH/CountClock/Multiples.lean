module

public import GSH.Panes.Gate
public import GSH.Ledger.Batch

@[expose] public section

/-!
Primary parameters of the count clock. H denotes the record
on a shifted offer, X the full angular tag. Every specification
of a period through d is given a common truncation height.
The choice of W can follow the choice of bottom codes.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}


theorem bundle (d : Nat) : ∃ n : Int, 2≤n ∧ ∀ q, 1≤q → q≤(d:Int) → q∣n := by
  induction d with
  | zero => exact ⟨2,Int.le_refl _,by intro q l h;omega⟩
  | succ d ih =>
    obtain ⟨n,v,m⟩ := ih
    refine ⟨n*(d+1),?_,?_⟩
    · rw [Int.mul_add,Int.mul_one]
      have := Int.mul_nonneg (show 0≤n by omega) (Int.natCast_nonneg d)
      omega
    · intro q l h
      by_cases e : q≤d
      · exact Int.dvd_trans (m _ l e) (Int.dvd_mul_right ..)
      · rw [show q=d+1 by omega];exact Int.dvd_mul_left ..

structure Tune (H : Type) where
  B : Int
  Y : Int
  Z : Int
  d : Int
  bottom : Bottom H B Y Z
  W : Int
  wp : 0<W
  wide : bottom.size∣W
  height : Int
  high : 2≤height
  divisible : ∀ q, 0<q → q≤d → q*W∣height

theorem tune (h : Listed H) (p : 0<a) (m : 0≤y) (r : 0≤z) (d : Int)
    (extra : Bottom H a y z → Int) (valid : ∀ b, 0<extra b) (margin : Int) :
    ∃ t : Tune H, t.B=a ∧ t.Y=y ∧ t.Z=z ∧ t.d=d ∧ margin<t.W ∧
      ∃ b : Bottom H a y z, b.T=t.bottom.T ∧ b.codeMod=t.bottom.codeMod ∧ extra b∣t.W := by
  obtain ⟨b⟩ := Counter.bottom h p m r
  obtain ⟨W,k,f,u,e⟩ := b.width _ (valid b) margin
  obtain ⟨n,i,j⟩ := bundle d.toNat
  have high : 2≤n*W := by
    have t := Int.mul_le_mul_of_nonneg_left (show 1≤W by omega) (show 0≤n by omega)
    rw [Int.mul_one] at t
    omega
  have div (q : Int) (l : 0<q) (h : q≤d) : q*W∣n*W :=
    Int.mul_dvd_mul (j q (by omega) (by omega)) (Int.dvd_refl _)
  exact ⟨⟨a,y,z,d,b,W,f,u,n*W,high,div⟩,rfl,rfl,rfl,rfl,k,b,rfl,rfl,e⟩

namespace Tune
variable (t : Tune H)

theorem td : t.bottom.T∣t.W := Int.dvd_trans t.bottom.tdiv t.wide
theorem cd : t.bottom.codeMod∣t.W := Int.dvd_trans t.bottom.cdiv t.wide
theorem bd : t.B∣t.W := Int.dvd_trans t.bottom.bdiv t.wide
theorem thick : 1000*(t.B+t.Y+t.Z+1)≤t.W :=
  Int.le_trans t.bottom.large (Int.le_of_dvd t.wp t.td)

def slope (q : Int) := t.height/(q*t.W)

theorem slope_eq (lo : 0<q) (hi : q≤t.d) : t.height=q*t.W*t.slope q :=
  (Int.mul_ediv_cancel' (t.divisible q lo hi)).symm

theorem slope_pos (lo : 0<q) (hi : q≤t.d) : 0<t.slope q := by
  have e := t.slope_eq lo hi
  have r := t.high
  apply Int.lt_of_not_ge
  intro k
  have h := Int.mul_le_mul_of_nonneg_left k (Int.le_of_lt (Int.mul_pos lo t.wp))
  rw [Int.mul_zero,←e] at h
  omega

theorem large : t.Z<t.W ∧ t.Y<t.W ∧ t.B<t.W := by
  have := t.bottom.yn
  have := t.bottom.xn
  have := t.bottom.bp
  have := t.thick
  omega
end Tune
end
end GSH.CountClock

