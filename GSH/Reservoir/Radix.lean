module

public import GSH.LowPulse.Address
public import GSH.Mix.Projection

@[expose] public section

/-!
Signed Euclidean splitting at an ordinary radix. No hypotheses
are imposed on mixed pairs beyond bounds on both summands.
-/
set_option autoImplicit false
namespace GSH.Reservoir
variable {a b x y z i j u v k t r δ : Int}

theorem modDigit (p : 0<b) (x : Int) : Digit b (x%b) :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt p),Int.emod_lt_of_pos _ p⟩

theorem quotient (p : 0<a) (h : Digit (a*b) z) :
    Digit b (z/a) :=
  ⟨Int.ediv_nonneg h.1 (Int.le_of_lt p),(Int.ediv_lt_iff_lt_mul p).mpr
    (by rw [Int.mul_comm];exact h.2)⟩

theorem join (p : 0<a) (h : Digit a x) (g : Digit b y) :
    Digit (a*b) (x+a*y) := by
  have t := Int.mul_le_mul_of_nonneg_left (show y+1≤b by have := g.2;omega)
      (Int.le_of_lt p)
  rw [Int.mul_add,Int.mul_one] at t
  exact ⟨Int.add_nonneg h.1 (Int.mul_nonneg (Int.le_of_lt p) g.1),
    by have := h.2;omega⟩

theorem sign (h : Digit a x) : Signed a x := by
  unfold Signed Digit at *
  omega

theorem joinSigned (p : 0<a) (h : Signed a x) (g : Signed b y) :
    Signed (a*b) (x+a*y) := by
  unfold Signed at *
  have q := Int.le_of_lt p
  have u := Int.mul_le_mul_of_nonneg_left (show y+1≤b by omega) q
  have v := Int.mul_le_mul_of_nonneg_left (show -b≤y-1 by omega) q
  rw [Int.mul_add,Int.mul_one] at u
  rw [Int.mul_neg,Int.mul_sub,Int.mul_one] at v
  omega

theorem zero (p : 0<a) (h : Digit a x) (g : Digit b y) :
    x+a*y=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro d
    have k := Int.mul_nonneg (Int.le_of_lt p) g.1
    have := h.1
    exact ⟨by omega,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
      (by rw [Int.mul_zero];omega)⟩
  · rintro ⟨rfl,rfl⟩;simp

theorem last (p : 0<a) (h : Digit a x) (g : Digit b y) :
    x+a*y=a*b-1 ↔ x=a-1 ∧ y=b-1 := by
  constructor
  · intro e
    have u := Int.mul_le_mul_of_nonneg_left (show y+1≤b by have := g.2;omega)
        (Int.le_of_lt p)
    rw [Int.mul_add,Int.mul_one] at u
    have := h.2
    have d : x=a-1 := by omega
    exact ⟨d,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
      (by rw [Int.mul_sub,Int.mul_one];omega)⟩
  · rintro ⟨rfl,rfl⟩
    rw [Int.mul_sub,Int.mul_one];omega

theorem access (p : 0<a) (h : Digit a x) (y : Int) :
    (x+a*y)%a=x ∧ (x+a*y)/a=y := by
  have u := (Int.ediv_emod_unique (q:=y) (r:=x) (a:=x+a*y) p).mpr ⟨rfl,h⟩
  exact ⟨u.2,u.1⟩

theorem below (p : 0<a) (m : 2≤δ) (l : Signed a x) (r : Signed a y)
    (h : Close (a*b) δ ((x+a*u)+(y+a*v)) z) :
    Close a δ (x+y) (z%a) ∧ Close b δ (u+v) (z/a) := by
  obtain ⟨e,lo,hi,eq⟩ := h
  rw [show x+a*u+(y+a*v)+e=x+y+e+a*(u+v) by rw [Int.mul_add];omega] at eq
  obtain ⟨g,k⟩ := Pack.split p eq
  rw [Int.add_mul_emod_self_left] at g
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt p),Int.add_comm] at k
  obtain ⟨i,j⟩ := Pack.carry p m l r lo hi
  exact ⟨⟨e,lo,hi,g.trans (Int.emod_emod ..).symm⟩,⟨_,i,j,k⟩⟩

end GSH.Reservoir

