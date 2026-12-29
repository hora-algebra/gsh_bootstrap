module

public import GSH.Mix.Carry

@[expose] public section

/-!
Cyclic distances and signed arithmetic lemmas used in the two-scale clock.
All radii and moduli are integers. The definition also makes sense at
modulus zero, where it measures ordinary absolute distance.
-/

set_option autoImplicit false
namespace GSH.Mix.Carry.Close
open GSH.Mix.Carry

variable {a b c u v w x y z r s : Int}

theorem mono (d : Close b u v r) (rs : r ≤ s) : Close b u v s := by
  obtain ⟨k,lo,hi⟩ := d
  exact ⟨k,by omega,by omega⟩

theorem near (lo : -r ≤ u-v) (hi : u-v ≤ r) : Close b u v r :=
  ⟨0, by rw [Int.zero_mul]; omega, by rw [Int.zero_mul]; omega⟩

theorem refl (u b : Int) : Close b u u 0 :=
  near (by omega) (by omega)

theorem symm (d : Close b u v r) : Close b v u r := by
  obtain ⟨k,lo,hi⟩ := d
  refine ⟨-k,?_⟩
  rw [Int.neg_mul]
  omega

theorem trans (d : Close b u v r) (e : Close b v w s) : Close b u w (r+s) := by
  obtain ⟨k,lo,hi⟩ := d
  obtain ⟨l,lo',hi'⟩ := e
  refine ⟨k+l,?_⟩
  rw [Int.add_mul]
  omega

theorem add (d : Close b u v r) (e : Close b x y s) : Close b (u+x) (v+y) (r+s) := by
  obtain ⟨k,lo,hi⟩ := d
  obtain ⟨l,lo',hi'⟩ := e
  refine ⟨k+l,?_⟩
  rw [Int.add_mul]
  omega

theorem sub (d : Close b u v r) (e : Close b x y s) : Close b (u-x) (v-y) (r+s) := by
  obtain ⟨k,lo,hi⟩ := d
  obtain ⟨l,lo',hi'⟩ := e
  refine ⟨k-l,?_⟩
  rw [Int.sub_mul]
  omega

theorem shift (d : Close b u v r) (x : Int) : Close b (u+x) (v+x) r := by
  simpa using d.add (refl x b)

theorem cancel (d : Close b (u+x) (v+x) r) : Close b u v r := by
  obtain ⟨k,l,h⟩ := d
  exact ⟨k,by omega,by omega⟩

theorem offset (d : Close b u v r) (k : Int) : Close b (u+k*b) v r := by
  obtain ⟨l,lo,hi⟩ := d
  refine ⟨l-k,?_⟩
  rw [Int.sub_mul]
  omega

theorem reduce (d : Close b u v r) (div : a ∣ b) : Close a u v r := by
  obtain ⟨k,lo,hi⟩ := d
  obtain ⟨l,h⟩ := div
  rw [h,Int.mul_comm a,←Int.mul_assoc] at lo hi
  exact ⟨k*l,lo,hi⟩

theorem rep (x b : Int) : Close b x (x%b) 0 := by
  refine ⟨-(x/b),?_⟩
  rw [Int.neg_mul,Int.mul_comm]
  have := Int.mul_ediv_add_emod x b
  omega

theorem congr (d : Close b u v 0) : u % b = v % b := by
  obtain ⟨k,lo,hi⟩ := d
  rw [show v = u+k*b by omega,Int.add_mul_emod_self_right]

theorem of_eq_mod (eq : u % b = v % b) : Close b u v 0 := by
  have f := rep u b
  rw [eq] at f
  exact f.trans (rep v b).symm

theorem canonical (d : Close b u v 0) (lu : 0 ≤ u) (hu : u < b)
    (lv : 0 ≤ v) (hv : v < b) : u = v := by
  have e := d.congr
  rwa [Int.emod_eq_of_lt lu hu,Int.emod_eq_of_lt lv hv] at e

theorem repL (d : Close b u v r) : Close b (u%b) v r := by
  simpa using (rep u b).symm.trans d

theorem repR (d : Close b u v r) : Close b u (v%b) r := by
  simpa using d.trans (rep v b)

theorem widenL (d : Close b (u%b) v r) : Close b u v r := by
  simpa using (rep u b).trans d

theorem widenR (d : Close b u (v%b) r) : Close b u v r := by
  simpa using d.trans (rep v b).symm

theorem via (d : Close b u x r) (e : Close b v x s) : Close b u v (r+s) :=
  d.trans e.symm

theorem add_bound (d : Close b u x r) (e : Close b v y s) (eq : u+v = z) :
    Close b z (x+y) (r+s) := eq ▸ d.add e

theorem radius (d : Close b u v r) : 0 ≤ r := by
  obtain ⟨_,lo,hi⟩ := d
  omega

end GSH.Mix.Carry.Close

