module

public import GSH.Mix.Scaled

@[expose] public section

/-!
Recovery of the actual projected pair in the bounded seam search
(§§7.11,14.2). The pair can be a coarse agreement. The argument compares
the scalar readings on the actual grid, without assuming any agreement
test, right certificate or validity of the fine tags.
-/

set_option autoImplicit false
namespace GSH.Mix.Mixed.Line
open GSH.Mix.Carry GSH.Mix.Tiles

variable {T : Type} {a : Line} {p p' c c' F F' α β α' β' R z : Int}
    {x y x' y' : Nat → Int}

/-- The separation property after removal of unusable angular tags. -/
structure Register (T : Type) (N R : Int) where
  used : T → Int → Prop
  sep : ∀ i j u v, used i u → used j v → Close N u v R → i=j

namespace Contact
variable (u : a.Contact p c F x y α β) (v : a.Contact p' c' F' x' y' α' β')
include u v

theorem rights {d : Int} (sub : d∣a.D) (near : -R≤c-c' ∧ c-c'≤R)
    (small : R≤a.P) :
    Close a.N (val a.c y a.m) (val a.c y' a.m) (R+4) ∧ Close d β β' (R+1) := by
  have pp := a.positive
  have this : 10000000*a.P≤a.B := a.large
  have := u.near
  have := v.near
  obtain ⟨j,e,h,l,r⟩ := a.good.drift
    (x:=u.z) (y:=v.z) (by change u.z+a.P<v.z+a.B ∧ v.z+a.P<u.z+a.B;omega)
  have eq : top a.P a.grid u.z - top a.P a.grid v.z = (j*a.N)*a.D+e := by
    rw [Int.mul_assoc]
    unfold top P
    unfold P at h
    omega
  have pd := a.pos
  have wide : R+1≤(R+1)*a.D :=
    by
      simpa using Int.mul_le_mul_of_nonneg_left (show 1≤a.D by omega) (show 0≤R+1 by omega)
  rw [show R+4=3+(R+1) by omega]
  exact Angular.right_near u.arms.bit v.arms.bit u.arms.rb v.arms.rb
    u.arms.right v.arms.right eq l r near.1 near.2 wide sub

theorem lefts (near : -R≤c-c' ∧ c-c'≤R)
    (sameP : p=p') (sameF : F=F') :
    Close a.N (val a.c x a.m) (val a.c x' a.m) (R+1) := by
  have l := u.arms.left
  have l' := v.arms.left
  have pd := a.pos
  obtain ⟨_,_⟩ := u.arms.lb
  obtain ⟨_,_⟩ := v.arms.lb
  have wide : R≤R*a.D := by
      simpa using Int.mul_le_mul_of_nonneg_left (show 1≤a.D by omega) (show 0≤R by omega)
  have b : -(R+1)≤val a.c x a.m-val a.c x' a.m ∧
      val a.c x a.m-val a.c x' a.m≤R+1 := by
    apply Angular.scale_bound pd
    · rw [Int.neg_mul,Int.add_mul,Int.one_mul,Int.sub_mul]
      omega
    · rw [Int.add_mul,Int.one_mul,Int.sub_mul]
      omega
  exact Close.near b.1 b.2

theorem same_shift (near : -R≤c-c' ∧ c-c'≤R) (sameP : p=p')
    (scale : R+a.P<a.S) (lift : a.S∣F) (lift' : a.S∣F') :
    F=F' := by
  have d := u.distance
  have d' := v.distance
  have h := u.placement
  have h' := v.placement
  have far := Int.dvd_sub lift lift'
  by_cases gt : F>F'
  · have := Int.le_of_dvd (show 0<F-F' by omega) far
    omega
  by_cases lt : F<F'
  · have := Int.le_of_dvd (show 0<F'-F by omega) (Int.dvd_sub lift' lift)
    omega
  omega

theorem exact_left (sameP : p=p') (sameF : F=F') (sameC : c=c') :
    val a.c x a.m = val a.c x' a.m ∧ α=α' := by
  have eq := v.arms.left
  rw [←sameP,←sameF,←sameC] at eq
  exact Angular.left_unique u.arms.lb v.arms.lb u.arms.left eq

theorem exact_right {d : Int} (sub : d∣a.D) (sameC : c=c') :
    Close a.N (val a.c y a.m) (val a.c y' a.m) 4 ∧ Close d β β' 1 :=
  u.rights v sub (R:=0) (by omega) (Int.le_of_lt a.positive)

end Contact

/-- A projected designation available at some gap in the search.
The left and right registers need not encode the same names.
No true positive congruence or literal placement test is asked for here. -/
def Present (a : Line) (left right : Register T a.N (10*R+100))
    (p z : Int) (pair : T × T) : Prop :=
  ∃ (c F α β : Int) (x y : Nat → Int),
      z≤c ∧ c≤z+R ∧ a.S∣F ∧ Nonempty (a.Contact p c F x y α β) ∧
      left.used pair.1 (val a.c x a.m) ∧ right.used pair.2 (val a.c y a.m)

theorem unique_pair (left right : Register T a.N (10*R+100))
    (small : R≤a.P) (scale : R+a.P<a.S)
    (i j : T × T) (l : a.Present left right p z i) (r : a.Present left right p z j) :
    i=j := by
  obtain ⟨c,F,α,β,x,y,l0,l1,d,⟨u⟩,iL,iR⟩ := l
  obtain ⟨c',F',α',β',x',y',r0,r1,d',⟨v⟩,jL,jR⟩ := r
  have near : -R≤c-c' ∧ c-c'≤R := by omega
  have eq := u.same_shift v near rfl scale d d'
  exact Prod.ext
    (left.sep _ _ _ _ iL jL ((u.lefts v near rfl eq).mono (by omega)))
    (right.sep _ _ _ _ iR jR
      ((u.rights v (Int.dvd_refl a.D) near small).1.mono (by omega)))

theorem marked (left right : Register T a.N (10*R+100))
    (small : R≤a.P) (scale : R+a.P<a.S)
    (physical : a.Contact p c F x y α β) (lo : z≤c) (hi : c≤z+R)
    (shift : a.S∣F) (i j : T) (l : left.used i (val a.c x a.m))
    (r : right.used j (val a.c y a.m)) :
    ∀ pair, a.Present left right p z pair ↔ pair=(i,j) := by
  have real : a.Present left right p z (i,j) :=
    ⟨_,_,_,_,_,_,lo,hi,shift,⟨physical⟩,l,r⟩
  exact fun pair => ⟨fun w => unique_pair left right small scale pair _ w real,
    fun e => e.symm ▸ real⟩

end GSH.Mix.Mixed.Line
