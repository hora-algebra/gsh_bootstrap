module

public import GSH.Mix.Guards

@[expose] public section

/-!
Explicit holes for the three-point masks used in §16.2. The larger
difference neighborhood contains the one-sided neighborhood as well.
-/

set_option autoImplicit false
namespace GSH.Mix.Holes
open GSH.Mix.Carry
open GSH.Mix.Guards

def U (d x : Int) := x=0 ∨ x=d ∨ x=3*d
def V (d y : Int) := (0≤y ∧ y<d) ∨ (2*d≤y ∧ y<4*d)
def D (d : Int) := Difference (V d) (U d)
def step (d : Int) := (d+1)/2
def order (d : Int) := 7*d
def leftShift (d R : Int) (j : Nat) :=
  (j*step d-(5*d+R))%order d

variable {d R v x y z : Int} {j : Nat}

theorem subset (h : V d v) : D d v := ⟨v,0,h,Or.inl rfl,by omega⟩

theorem allowed (p : 0<d) (a : U d x) (b : V d y) :
    0≤x+y ∧ x+y<order d := by
  unfold U at a
  unfold V at b
  unfold order
  omega

theorem covers (_p : 0<d) (lo : 0≤z) (hi : z<order d) :
    ∃ x y, U d x ∧ V d y ∧ x+y=z := by
  unfold order at hi
  by_cases first : z<d
  · exact ⟨0,z,Or.inl rfl,Or.inl ⟨lo,first⟩,by omega⟩
  by_cases second : z<2*d
  · exact ⟨d,z-d,Or.inr (Or.inl rfl),Or.inl ⟨by omega,by omega⟩,by omega⟩
  by_cases third : z<4*d
  · exact ⟨0,z,Or.inl rfl,Or.inr ⟨by omega,by omega⟩,by omega⟩
  by_cases fourth : z<5*d
  · exact ⟨d,z-d,Or.inr (Or.inl rfl),Or.inr ⟨by omega,by omega⟩,by omega⟩
  · exact ⟨3*d,z-3*d,Or.inr (Or.inr rfl),Or.inr ⟨by omega,by omega⟩,by omega⟩

theorem region (hit : D d v) :
    (-3*d≤v ∧ v< -2*d) ∨ (-d≤v ∧ v<4*d) := by
  obtain ⟨y,x,hy,hx,eq⟩ := hit
  unfold U at hx
  unfold V at hy
  omega

theorem hole (p : 0<R) (wide : 100*R<d)
    (lo : 5*d+R ≤ x) (hi : x < 6*d-R) :
    ¬NearSet (order d) R (D d) x := by
  rintro ⟨v,hv,k,l,h⟩
  have limit := region hv
  have pos : 0 ≤ order d := by unfold order; omega
  by_cases nonneg : 0 ≤ k
  · have := Int.mul_nonneg nonneg pos
    omega
  by_cases borrow : k= -1
  · rw [borrow,Int.neg_mul,Int.one_mul,order] at l h
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show k≤ -2 by omega) pos
    unfold order at this l h
    omega

theorem remove_residue (d R z : Int) (j : Nat) :
    Close (order d) (z-leftShift d R j)
      ((z%order d)-(j*step d-(5*d+R))) 0 :=
  (Close.rep z _).sub (Close.rep _ _).symm

/-- Fourteen predetermined translates of the hole cover all residues. -/
theorem avoid (p : 0<R) (wide : 100*R<d) (z : Int) :
    ∃ j : Nat, j<14 ∧ ¬NearSet (order d) R (D d) (z-leftShift d R j) := by
  have pos : 0<order d := by unfold order; omega
  have ts : 0<step d := by unfold step; omega
  have reach : order d≤14*step d := by unfold step order; omega
  have len : step d ≤ d-2*R := by unfold step; omega
  let x := z % order d
  have lo : 0≤x := Int.emod_nonneg z (Int.ne_of_gt pos)
  have hi : x<order d := Int.emod_lt_of_pos z pos
  let j := (x/step d).toNat
  have jq : (j:Int)=x/step d := Int.toNat_of_nonneg
    (Int.ediv_nonneg lo (Int.le_of_lt ts))
  have ht : x/step d<14 := Int.ediv_lt_of_lt_mul ts (by omega)
  have low := Int.emod_nonneg x (Int.ne_of_gt ts)
  have high := Int.emod_lt_of_pos x ts
  have eq : (j:Int)*step d+x%step d=x := by
    rw [jq,Int.mul_comm,Int.mul_ediv_add_emod]
  have strong := hole (x := x-(j*step d-(5*d+R))) p wide (by omega) (by omega)
  refine ⟨j,by omega,?_⟩
  rintro ⟨v,diff,raw⟩
  have lifted := (remove_residue d R z j).symm.trans raw
  exact strong ⟨v,diff,lifted.mono (by omega)⟩

end GSH.Mix.Holes

