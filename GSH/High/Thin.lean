module

public import GSH.High.Words

@[expose] public section

/-!
Strict past selection. A long gap in the delayed markers can never
be hidden by the thinning test. At a boundary where not enough
past is available the test is simply negative.
-/

set_option autoImplicit false
namespace GSH.High
open GSH.Mix.Period GSH.Mix.Keys GSH.Avoider GSH.Mix.Runs

variable {A : Type} {x y i j b : Int} {n : Nat} {f h : Line A}

def Aligned (f h : Line A) (x y l r : Int) :=
  Same l r (shift f x) (shift h y)

theorem future_eq (Z : Ranks A b n) (pos : 0<b) {l r : Int}
    (a : Aligned f h x y l r) (lo : l≤i) (hi : i+61*b≤r) :
    Z.future f (x+i) ↔ Z.future h (y+i) := by
  have eq : MatchAt f h (x+i+40*b-b) (y+i+40*b-b) (22*b) := by
    intro v vl vr
    have t := a (i+40*b-b+v) (by omega) (by omega)
    unfold shift at t
    rwa [show x+(i+40*b-b+v)=x+i+40*b-b+v by omega,
        show y+(i+40*b-b+v)=y+i+40*b-b+v by omega] at t
  exact ⟨Z.transport pos eq,Z.transport pos eq.flip⟩

theorem past_eq (L : Ranks A b n) (pos : 0<b) {l r : Int}
    (a : Aligned f h x y l r) (lo : l≤i-61*b) (hi : i≤r) :
    L.past f (x+i) ↔ L.past h (y+i) := by
  have eq : MatchAt f h (x+i-60*b-b) (y+i-60*b-b) (22*b) := by
    intro v vl vr
    have t := a (i-60*b-b+v) (by omega) (by omega)
    unfold shift at t
    rwa [show x+(i-60*b-b+v)=x+i-60*b-b+v by omega,
        show y+(i-60*b-b+v)=y+i-60*b-b+v by omega] at t
  exact ⟨L.transport pos eq,L.transport pos eq.flip⟩

structure Thin (A : Type) where
  b : Int
  g : Int
  pos : 0<b
  width : 1000*(100*b+1)<g
  nZ : Nat
  nL : Nat
  Z : Ranks A b nZ
  L : Ranks A (10*g) nL

namespace Thin
variable (a : Thin A)

def R := 1000000*a.g
def lag := 100*a.b+1
def d := 10*a.g

theorem gp : 0<a.g := by have := a.pos; have := a.width; omega
theorem large : 1000*a.lag<a.g := a.width
theorem lp : 0<a.lag := by have := a.pos; unfold lag; omega

def U (f : Line A) (x : Int) := a.Z.future f (x-a.lag)
def cold (f : Line A) (x : Int) :=
  a.U f x ∧ ∀ i, -2*a.g≤i → i<0 → ¬a.U f (x+i)
def candidate (f : Line A) (x : Int) :=
  a.U f x ∧ ∃ i, -2*a.g≤i ∧ i≤0 ∧ a.L.past f (x+i) ∧
    ∀ j, i≤j → j<0 → ¬a.U f (x+j)
def B (f : Line A) (x : Int) :=
  a.cold f x ∨ a.candidate f x ∧ ∀ j, -2*a.g≤j → j<0 → ¬a.cold f (x+j)

theorem active (p : a.B f x) : a.U f x := p.elim (·.1) (·.1.1)

theorem spaced (p : a.B f x) (q : a.B f y) (lt : x<y) : x+a.g≤y := by
  have u := a.active p
  by_cases near : y<x+a.g
  · exfalso
    have adv : x-y<0 := by omega
    rcases q with h | ⟨⟨_,j,lo,hi,b,stop⟩,before⟩
    · exact h.2 (x-y) (by omega) adv (by rw [show y+(x-y)=x by omega];exact u)
    rcases p with hit | ⟨⟨_,i,lo',hi',c,_⟩,_⟩
    · exact before (x-y) (by omega) adv (by rw [show y+(x-y)=x by omega];exact hit)
    have le : x-y<j := by
      by_cases good : j≤x-y
      · exact False.elim (stop _ good adv (by rw [show y+(x-y)=x by omega];exact u))
      omega
    have := a.L.bwd_space f _ _ c b (by omega)
    omega
  omega

theorem visible (e : Aligned f h x y (-a.R) 0) : a.B f x ↔ a.B h y := by
  have pos := a.pos
  have width := a.width
  have now : ∀ i, -4*a.g≤i → i≤0 → (a.U f (x+i) ↔ a.U h (y+i)) := by
    intro i lo hi
    unfold U
    rw [show x+i-a.lag=x+(i-a.lag) by omega,show y+i-a.lag=y+(i-a.lag) by omega]
    exact future_eq _ pos e (by unfold R lag;omega) (by unfold lag;omega)
  have here := now 0 (by omega) (by omega)
  simp only [Int.add_zero] at here
  have first : ∀ i, -2*a.g≤i → i≤0 → (a.cold f (x+i) ↔ a.cold h (y+i)) := by
    intro i lo hi
    unfold cold
    rw [now i (by omega) hi]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro low
    apply forall_congr'
    intro neg
    rw [Int.add_assoc,Int.add_assoc,now (i+j) (by omega) (by omega)]
  have fst := first 0 (by omega) (by omega)
  simp only [Int.add_zero] at fst
  have second : a.candidate f x ↔ a.candidate h y := by
    unfold candidate
    rw [here]
    apply and_congr_right
    intro _
    apply exists_congr
    intro i
    apply and_congr_right
    intro lo
    apply and_congr_right
    intro hi
    rw [past_eq a.L (by omega) e (by unfold R;omega) hi]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro l
    apply forall_congr'
    intro u
    rw [now j (by omega) (by omega)]
  unfold B
  rw [fst,second]
  apply or_congr_right
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro lo
  apply forall_congr'
  intro hi
  rw [first i lo (by omega)]


theorem at_or_after (l : a.L.past f x) (u : a.U f y) (le : x≤y) :
    ∃ p, x-2*a.g≤p ∧ p≤y ∧ a.B f p := by
  have gp := a.gp
  obtain ⟨t,xt,hit,first⟩ := earliest (P:=a.U f) ⟨y,le,u⟩
  have ty : t≤y := by
    by_cases no : y<t
    · exact False.elim (first _ le no u)
    omega
  by_cases far : x+2*a.g<t
  · exact ⟨t,by omega,ty,.inl ⟨hit,fun i lo hi => first _ (by omega) (by omega)⟩⟩
  by_cases prev : ∃ i, -2*a.g≤i ∧ i<0 ∧ a.cold f (t+i)
  · obtain ⟨i,lo,hi,z⟩ := prev
    exact ⟨_,by omega,by omega,.inl z⟩
  have c : a.candidate f t :=
    ⟨hit,x-t,by omega,by omega,by rwa [show t+(x-t)=x by omega],
       fun i lo hi => first _ (by omega) (by omega)⟩
  exact ⟨t,by omega,ty,.inr ⟨c,fun i lo hi h => prev ⟨i,lo,hi,h⟩⟩⟩

/-- The dependence on the maximum allowed length of a low-period
interval is confined to the gap budget. -/
def gap (m : Nat) : Int :=
  1000*(a.R+a.nZ*a.b+a.nL*(10*a.g)+m+1)

theorem gap_size (m : Nat) :
    100*(a.R+a.nZ*a.b+a.nL*(10*a.g)+m)<a.gap m ∧
    100*a.R<a.gap m ∧ 0<a.gap m := by
  have := a.gp
  have := Int.mul_nonneg (show 0≤(a.nZ:Int) by omega) (Int.le_of_lt a.pos)
  have := Int.mul_nonneg (show 0≤(a.nL:Int) by omega) (show 0≤10*a.g by omega)
  unfold gap R
  omega

def High (m : Nat) (f : Line A) (s t : Int) : Prop :=
  ∀ l r, s≤l → r≤t → l+m≤r → ¬ Low a.d l r f

variable {s t : Int} {m : Nat}

theorem interval (ok : a.High m f s t) (lo : s≤x) (hi : x+a.gap m≤t) :
    (∃ z, x+a.R≤z ∧ z+2*a.R≤x+a.gap m ∧ a.Z.future f z) ∧
    (∃ p, x+a.R≤p ∧ p≤x+a.gap m ∧ a.B f p) := by
  have large := a.gap_size m
  have gp := a.gp
  have bp := a.pos
  have w := a.width
  have := Int.mul_nonneg (show 0≤(a.nZ:Int) by omega) (Int.le_of_lt a.pos)
  have := Int.mul_nonneg (show 0≤(a.nL:Int) by omega) (show 0≤10*a.g by omega)
  unfold R at *
  let Δ := 1000000*a.g+a.nZ*a.b+a.nL*(10*a.g)+m
  have d0 : 1000000*a.g≤Δ := by unfold Δ;omega
  have d1 : 100*Δ<a.gap m := large.1
  have d2 : (a.nZ:Int)*a.b+1000000*a.g+m≤Δ := by unfold Δ;omega
  have d3 : (a.nL:Int)*(10*a.g)+1000000*a.g+m≤Δ := by unfold Δ;omega
  have late : ∃ z, x+8*Δ≤z ∧ z≤x+12*Δ ∧ a.Z.future f z := by
    apply Classical.byContradiction
    intro no
    obtain ⟨p,h,p0,sp,per,matchZ⟩ := a.Z.no_future bp
      (show x+10*Δ≤x+10*Δ+m by omega)
      (fun z l u hit => no ⟨z,by omega,by omega,hit⟩)
    exact ok _ _ (by omega) (by omega) (by omega)
      ⟨p,h,p0,by unfold d;omega,per,matchZ⟩
  obtain ⟨z,zl,zr,post⟩ := late
  refine ⟨⟨z,by omega,by omega,post⟩,?_⟩
  have early : ∃ l, x+2*Δ≤l ∧ l≤x+6*Δ ∧ a.L.past f l := by
    apply Classical.byContradiction
    intro no
    obtain ⟨p,h,p0,sp,per,matchL⟩ := a.L.no_past (by omega)
      (show x+4*Δ≤x+4*Δ+m by omega)
      (fun l low u hit => no ⟨l,by omega,by omega,hit⟩)
    exact ok _ _ (by omega) (by omega) (by omega)
      ⟨p,h,p0,by unfold d;omega,per,matchL⟩
  obtain ⟨l,ll,lr,strong⟩ := early
  have hit : a.U f (z+a.lag) := by unfold U; rwa [Int.add_sub_cancel]
  have := a.lp
  have := a.large
  obtain ⟨p,left,right,b⟩ := a.at_or_after strong hit (by omega)
  exact ⟨p,by omega,by omega,b⟩



def past (c : A) (w : Word A) :=
  (w.length:Int)=a.R ∧ a.B (line c w) a.R

theorem site_past (c : A) (w : Word A) {p : Nat} (valid : p≤w.length) :
    a.past c ((w.take p).drop (p-a.R.toNat)) ↔
      a.R≤p ∧ a.B (line c w) p := by
  have rp : 0<a.R := by unfold R; have := a.gp; omega
  have len : ((((w.take p).drop (p-a.R.toNat)).length:Int)=a.R) ↔ a.R≤p := by
    simp only [List.length_drop,List.length_take]
    omega
  unfold past
  rw [len]
  apply and_congr_right
  intro r
  apply a.visible
  intro i lo hi
  have eq := past_window c w p a.R.toNat (by omega) (a.R+i) (by omega) (by omega)
  unfold shift at *
  rw [show (p:Int)-a.R.toNat+(a.R+i)=p+i by omega] at eq
  exact eq

theorem make (enum : Listed A) {g : Int} (p : 0<b) (big : 1000*(100*b+1)<g) :
    ∃ e : Thin A, e.b=b ∧ e.g=g := by
  obtain ⟨s,all⟩ := enum
  have small : GSH.Mix.Small (fun _ : A => True) s.length :=
    ⟨s,Nat.le_refl _,fun x _ => all x⟩
  obtain ⟨Z⟩ := ranks small b
  obtain ⟨L⟩ := ranks small (10*g)
  exact ⟨⟨b,g,p,big,_,_,Z,L⟩,rfl,rfl⟩

end Thin
end GSH.High

