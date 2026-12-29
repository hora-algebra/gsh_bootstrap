module

public import GSH.FineSignal.Scale

@[expose] public section

/-!
Physical arithmetic in the fine block. The two reserved end
digits accommodate the full signed ranges without carry loss.
-/

set_option autoImplicit false
namespace GSH.FineSignal.Scale
open Ordinary Pack
variable {L H : Type} {r : Int} {m : Nat}
variable (S : Scale L H m r)

def Lhs (t : S.T) (x : S.X) := S.A.Lhs t x ∧ ∃ y, S.A.Rhs t y
def Rhs (t : S.T) (y : S.X) (u v : Int) :=
  S.A.Rhs t y ∧ Digit S.P (S.phase t+u) ∧ Digit 26 v ∧ ∃ x, S.A.Lhs t x

theorem live {t : S.T} {x y : S.X} (a : S.A.Lhs t x) (b : S.A.Rhs t y) :
    S.Lhs t x ∧ S.Rhs t y 0 0 :=
  ⟨⟨a,y,b⟩,b,by simpa using S.phase_bounds t,by unfold Digit;decide,x,a⟩

theorem ps (t : S.T) : Signed S.P (S.phase t) := by
  have := S.pp
  obtain ⟨_,_⟩ := S.phase_bounds t
  unfold Signed; omega

theorem us {t : S.T} {u : Int} (p : Digit S.P (S.phase t+u)) : Signed S.P u := by
  obtain ⟨_,_⟩ := S.phase_bounds t
  unfold Signed; unfold Digit at p
  omega


theorem sjoin {P W a b : Int} (p : 0<P) (l : Signed P a) (h : Signed W b) :
    Signed (P*W) (a+P*b) := by
  unfold Signed at *
  have e₁ := Int.mul_le_mul_of_nonneg_left (show 1-W≤b by omega) (Int.le_of_lt p)
  have e₂ := Int.mul_le_mul_of_nonneg_left (show b≤W-1 by omega) (Int.le_of_lt p)
  grind

def zone (i : Fin 8) (a : Int) :=
  S.Q*bias i-S.Q < a ∧ a < S.Q*bias i+S.Q

theorem separated {i j : Fin 8} {a b : Int} (ij : i<j) (e : S.zone i a) (f : S.zone j b) :
    a+10*m < b := by
  have h := Int.mul_le_mul_of_nonneg_left (order j i ij) (Int.le_of_lt S.qp)
  rw [Int.mul_add] at h
  have h' := Int.mul_le_mul_of_nonneg_left (show 1≤S.W from S.wp) (Int.le_of_lt S.pp)
  rw [Int.mul_one] at h'
  change 10*m≤S.Q at h'
  unfold zone at *
  omega

variable {S} {t : S.T} {x y : S.X} {u v : Int}

theorem lies (a : S.Lhs t x) : S.zone (S.band t) (S.left t x) := by
  have j : Signed S.W (S.pack x) := signed _ (S.A.tuples.lb a.1) _
  have l : Signed S.Q (S.phase t+S.P*S.pack x) := sjoin S.pp (S.ps t) j
  unfold zone left
  unfold Signed at l
  omega


theorem phase_exact (x : S.X) (t : S.T) : S.left t x%m=S.phase t := by
  let u := S.pack x+S.W*bias (S.band t)
  have eq : S.left t x=S.phase t+S.P*u := by unfold left Q u;grind
  have f : S.phase t≥0 := (S.phase_bounds t).1
  have h : S.phase t<m := by have := (S.A.G.aux t).2.isLt;unfold phase;omega
  rw [eq]
  exact (Int.emod_emod_of_dvd _ S.multiple).symm.trans (by
    rw [Int.add_mul_emod_self_left,Int.emod_emod_of_dvd _ S.multiple,Int.emod_eq_of_lt f h])

theorem lb (a : S.Lhs t x) : Digit S.N (S.left t x) := by
  obtain ⟨lo,hi⟩ := bias_bounds (S.band t)
  have x₁ := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt S.qp)
  have x₂ := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt S.qp)
  obtain ⟨_,_⟩ := lies a
  have := S.qp
  unfold Digit N
  omega

theorem rb (b : S.Rhs t y u v) : Signed S.N (S.right t y u v) := by
  have j : Signed S.W (S.pack y) := signed _ (S.A.tuples.rb b.1) _
  have lo : Signed S.Q (u+S.P*S.pack y) := sjoin S.pp (S.us b.2.1) j
  apply sjoin S.qp lo
  obtain ⟨_,_⟩ := bias_bounds (S.band t)
  obtain ⟨_,_⟩ := b.2.2.1
  unfold Signed
  omega

end GSH.FineSignal.Scale
