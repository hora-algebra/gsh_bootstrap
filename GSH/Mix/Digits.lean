module

public import GSH.Mix.Holes
public import GSH.Mix.Greedy

@[expose] public section

/-!
One-digit masks for the constructive per-module filters. A single
odd choice d works for both the separation and the hole comparisons.
-/

set_option autoImplicit false
namespace GSH.Mix.Filters
open GSH.Mix.Carry GSH.Mix.Holes GSH.Mix.Guards

inductive Role where
  | blank
  | zero
  | high
  | mask (x : Int)
  deriving DecidableEq

namespace Role
def legal (d : Int) : Role → Prop
  | .mask x => -3*d≤x ∧ x<4*d
  | _ => True

def left (d : Int) (r : Role) (x : Int) : Prop :=
  match r with
  | .blank => x=0
  | .zero => 0≤x ∧ x<order d
  | .high => 0≤x+d ∧ x+d<order d
  | .mask a => U d (x-a)

def right (d : Int) (r : Role) (x : Int) : Prop :=
  match r with
  | .blank => 0≤x ∧ x<order d
  | .zero => x=0
  | .high => x=d
  | .mask a => V d (x+a)

variable {d x y z : Int} {r : Role}

theorem count (d : Int) :
    Small (Role.legal d) (3+(7*d).toNat) := by
  have plain : Small (fun r => r=blank ∨ r=zero ∨ r=high) 3 :=
    ⟨[blank,zero,high],by simp,fun _ h => by simpa using h⟩
  have shifts : Small (fun x => -3*d≤x ∧ x<4*d) (7*d).toNat := by
    have nums : Small (fun i : Nat => i < (7*d).toNat) (7*d).toNat :=
      ⟨List.range _,by simp,fun _ h => List.mem_range.mpr h⟩
    exact nums.inverse (fun x => (x+3*d).toNat) (fun _ h => by omega)
      (fun _ _ a b eq => by omega)
  apply (plain.or (shifts.image mask)).implies
  intro r hr
  cases r with
  | mask x => exact Or.inr ⟨x,hr,rfl⟩
  | _ => simp

theorem left_bounded (p : 0<d) (ok : legal d r) (a : left d r x) :
    -order d < x ∧ x<order d := by
  cases r <;> simp only [left,legal,U,order] at * <;> omega

theorem right_bounded (p : 0<d) (ok : legal d r) (a : right d r y) :
    -order d < y ∧ y<order d := by
  cases r <;> simp only [right,legal,V,order] at * <;> omega

theorem sums (p : 0<d) (r : Role) (z : Int) :
    (∃ x y, left d r x ∧ right d r y ∧ x+y=z) ↔ 0≤z ∧ z<order d := by
  constructor
  · rintro ⟨x,y,a,b,eq⟩
    cases r with
    | mask h =>
      have c := allowed (x := x-h) (y := y+h) p a b
      omega
    | _ => simp only [left,right] at a b; omega
  · intro range
    cases r with
    | blank => exact ⟨0,z,rfl,range,by omega⟩
    | zero => exact ⟨z,0,range,rfl,by omega⟩
    | high => exact ⟨z-d,d,by simp [left,range],rfl,by omega⟩
    | mask a =>
      obtain ⟨x,y,l,r,e⟩ := covers p range.1 range.2
      exact ⟨x+a,y-a,by simp [left,l],by simp [right,r],by omega⟩

end Role

structure Size (d R : Int) : Prop where
  pos : 0<R
  wide : 100*R<d
  odd : d%2=1

variable {d R x y z a : Int}

def center (d x : Int) := (x+3*d)%order d-3*d
def half (d x : Int) := if x%2=0 then x/2 else (x+order d)/2

namespace Size

theorem dp (p : Size d R) : 0<d := by
  have := p.pos
  have := p.wide
  omega

theorem centered (p : Size d R) (x : Int) :
    Role.legal d (.mask (center d x)) ∧ Close (order d) (center d x) x 0 := by
  have pos : 0<order d := by unfold order; have := p.dp; omega
  have lo := Int.emod_nonneg (x+3*d) (Int.ne_of_gt pos)
  have hi := Int.emod_lt_of_pos (x+3*d) pos
  constructor
  · unfold center
    simp only [Role.legal]
    unfold order at *
    omega
  · have h := (Close.rep (x+3*d) (order d)).symm.shift (-3*d)
    have eq : x+3*d+ -3*d=x := by omega
    rw [eq] at h
    simpa [center,Int.sub_eq_add_neg,Int.neg_mul] using h

theorem twice (p : Size d R) (x : Int) :
    Close (order d) (2*half d x) x 0 := by
  have odd := p.odd
  unfold half
  split
  · exact Close.near (by omega) (by omega)
  · refine ⟨-1,?_⟩
    unfold order
    omega

/-- The relative separation used when the other source is the very
tag whose right vector has to be rejected. -/
theorem disjoint_role (p : Size d R) :
    ∃ q : Role, Role.legal d q ∧ ∀ x y, Role.left d q x →
      Role.right d q y → ¬Close (order d) y x R := by
  let t := 5*d+R
  let a := center d (half d t)
  have pair := p.centered (half d t)
  have h : Close (order d) (a+a) t 0 := by
    rw [show a+a=2*a by omega]
    have α : Close (order d) (2*a) (2*half d t) 0 := by
      rw [show 2*a=a+a by omega,show 2*half d t=half d t+half d t by omega]
      exact pair.2.add pair.2
    exact α.trans (p.twice t)
  refine ⟨.mask a,pair.1,?_⟩
  intro x y hx hy near
  have v : D d ((y+a)-(x-a)) := ⟨_,_,hy,hx,rfl⟩
  have cmp : Close (order d) ((y+a)-(x-a)) (a+a) R := by
    rw [show (y+a)-(x-a)=y+(a+a)-x by omega]
    have c := near.shift (a+a)
    obtain ⟨k,lo,hi⟩ := c
    exact ⟨k,by omega,by omega⟩
  have lim : t<6*d-R := by unfold t; have := p.pos; have := p.wide; omega
  exact hole p.pos p.wide (Int.le_refl t) lim
    ⟨_,v,(cmp.trans h).symm.mono (by omega)⟩

theorem high_ne_zero (p : Size d R) : ¬Close (order d) 0 d R := by
  rintro ⟨k,lo,hi⟩
  have := p.pos
  have := p.wide
  by_cases kp : 0<k
  · have := Int.mul_le_mul_of_nonneg_right (show 1≤k by omega)
      (show 0≤order d by unfold order; omega)
    unfold order at *
    omega
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (show k≤0 by omega)
      (show 0≤order d by unfold order; omega)
    unfold order at *
    omega
end Size

open Classical in
noncomputable def chosen (d R : Int) (double : Prop) (j : Nat) :=
  let t := -leftShift d R j
  center d (if double then half d t else t)

namespace Size
variable {j : Nat}

theorem usable (p : Size d R) (double : Prop) (j : Nat) :
    Role.legal d (.mask (chosen d R double j)) := by
  unfold chosen
  exact (p.centered _).1

theorem single (p : Size d R) {double : Prop} (no : ¬double)
    (yok : Role.right d (.mask (chosen d R double j)) y)
    (near : Close (order d) z y R) :
    NearSet (order d) R (D d) (z-leftShift d R j) := by
  let h := leftShift d R j
  let a := chosen d R double j
  have ca : Close (order d) a (-h) 0 := by
    simp [a,chosen,no,h,(p.centered _).2]
  have k : Close (order d) (z-h) (y+a) R := by
    rw [Int.sub_eq_add_neg]
    simpa using near.add ca.symm
  exact ⟨y+a,Holes.subset yok,k⟩

theorem double (p : Size d R) {same : Prop} (yes : same)
    (xok : Role.left d (.mask (chosen d R same j)) x)
    (yok : Role.right d (.mask (chosen d R same j)) y)
    (near : Close (order d) z (y-x) R) :
    NearSet (order d) R (D d) (z-leftShift d R j) := by
  let h := leftShift d R j
  let a := chosen d R same j
  have ca : Close (order d) a (half d (-h)) 0 := by
    simp [a,chosen,yes,h,(p.centered _).2]
  have cc : Close (order d) (-h) (a+a) 0 := by
    have hd := (p.twice (-h)).symm
    rw [show 2*half d (-h)=half d (-h)+half d (-h) by omega] at hd
    exact hd.trans (ca.symm.add ca.symm)
  have k : Close (order d) (z-h) ((y+a)-(x-a)) R := by
    rw [Int.sub_eq_add_neg,show (y+a)-(x-a)=y-x+(a+a) by omega]
    simpa using near.add cc
  exact ⟨_,⟨y+a,x-a,yok,xok,rfl⟩,k⟩

end Size
end GSH.Mix.Filters
