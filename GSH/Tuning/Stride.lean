module

public import GSH.Tuning.Coarse

@[expose] public section

/-! The physical stride is tuned before the guard and the upper stages. -/
set_option autoImplicit false
namespace GSH.Tuning
open Orbit Pilot Pinning Mix.Residues
variable {A E : Type} {n k K m : Nat} {τ u v w M b F P : Int}

variable {y : Int}
structure Width (M b F P y : Int) (d : Nat) : Prop where
  pos : 0<d
  ample : F*P≤d
  factor : F*P∣(d:Int)
  room : M*(F*P)*b≤y*d ∧ 1000*(M*b)≤y*d

theorem stride (c : Pair M b y F P) (yp : 0<y) (lo : Int) :
    ∃ d : Nat, lo<y*d ∧ Width M b F P y d := by
  let v := max (max (lo+1) (M*(F*P)*b)) (max (1000*(M*b)) 1)
  have p := Int.mul_pos c.fp c.pp
  have e : 1≤v := by unfold v;omega
  let d := F*P*v
  have h : v≤d := by
    have := Int.mul_le_mul_of_nonneg_right (show 1≤F*P by omega) (show 0≤v by omega)
    rwa [Int.one_mul] at this
  have j : F*P≤d := by
    have := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt p)
    rwa [Int.mul_one] at this
  have l : d≤y*d := by
    have := Int.mul_le_mul_of_nonneg_right (show 1≤y by omega) (show 0≤d by omega)
    rwa [Int.one_mul] at this
  have eq : (d.toNat:Int)=d := Int.toNat_of_nonneg (by omega)
  refine ⟨d.toNat,?_,by omega,by omega,by rw [eq];exact Int.dvd_mul_right ..,?_⟩
  · rw [eq]
    unfold v at h
    omega
  rw [eq]
  unfold v at h
  omega

end GSH.Tuning
