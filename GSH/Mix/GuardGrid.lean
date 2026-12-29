module

public import GSH.Mix.PureGrid
public import GSH.Mix.Guards
public import GSH.Mix.Sectors

@[expose] public section

/-!
A single angular register, its actual delayed grid, canonical
transmission digits and unilateral earlier comparison. No grid
translation across the terminal break is assumed.
-/

set_option autoImplicit false
namespace GSH.Mix.Mixed
open GSH.Mix.Tiles GSH.Mix.Carry GSH.Mix.Shift GSH.Mix.Sectors

structure Line where
  c : Clock
  m : Nat
  D : Int
  pos : 0<D
  bottom : 200+7*c.lost m<c.b 0
  B : Int
  large : 10000000*(c.w m*D)≤B
  action : Program (c.w m*D) B
  delay : action.delay=50*(c.w m*D)
  o : Int
  signals : List Int
  ordered : signals.Pairwise (· < ·)

namespace Line

variable (a : Line)

abbrev N := a.c.w a.m
abbrev P := a.N*a.D
abbrev H := 10*a.P
abbrev K := 1000*a.H
abbrev S := a.action.S

def grid := a.action.run a.o a.signals

theorem good : Valid a.P a.B a.grid := a.action.run_ok _ _

theorem npos : 0<a.N := a.c.pos _
theorem positive : 0<a.P := a.good.pos

def point := a.good.point a.pos
def t (x : Int) := (a.point x).angle
def rem (x : Int) := (a.point x).digit
def s (x : Int) := anchor a.D a.P a.grid x
def j (x : Int) := a.s x+a.K
def δ (p J : Int) := (a.t (a.j p+J)-a.t (a.j p))%a.N
def δ' (w L : Int) := (a.t (w+L)-a.t w)%a.N
def probe (c b β : Int) := c+b*a.D+β+a.K
noncomputable def digits (x : Int) := Sectors.digits a.c a.m x
noncomputable def terms (p J : Int) (i : Nat) :=
  a.digits (a.t p) i + a.digits (a.δ p J) i

theorem canonical (x : Int) : Canonical a.c (a.digits x) a.m :=
  (equation a.c a.m x).1

theorem value {x : Int} (lo : 0≤x) (hi : x<a.N) :
    val a.c (a.digits x) a.m=x :=
  (equation a.c a.m x).2.trans (Int.emod_eq_of_lt lo hi)

theorem t_val (x : Int) :
    val a.c (a.digits (a.t x)) a.m=a.t x :=
  a.value (a.point x).ok.angle.1 (a.point x).ok.angle.2

theorem δ_val (p J : Int) :
    val a.c (a.digits (a.δ p J)) a.m=a.δ p J :=
  a.value (Int.emod_nonneg _ (Int.ne_of_gt a.npos)) (Int.emod_lt_of_pos _ a.npos)

theorem δ'_val (w L : Int) :
    val a.c (a.digits (a.δ' w L)) a.m=a.δ' w L :=
  a.value (Int.emod_nonneg _ (Int.ne_of_gt a.npos)) (Int.emod_lt_of_pos _ a.npos)

theorem anchor_range (p : Int) : p≤a.s p ∧ a.s p<p+a.P := by
  have h := a.good.distance_range a.pos p
  unfold s anchor P
  unfold Angular.Ordinary at h
  omega

theorem anchor_eq (p : Int) : a.s p=p+a.t p*a.D+a.rem p := by
  have h := (a.point p).ok.eq
  unfold s t rem anchor distance P
  dsimp only [point,Valid.point] at h ⊢
  omega

theorem j_range (p : Int) : p+a.K≤a.j p ∧ a.j p<p+a.K+a.P := by
  have := a.anchor_range p
  unfold j
  omega

variable {x y p J F c w L : Int}

theorem aligned (near : x-y≤2*a.K ∧ y-x≤2*a.K) :
    (a.point x).Aligned (a.point y) := by
  have := a.positive
  have : 10000000*a.P≤a.B := a.large
  unfold K H at near
  exact a.good.aligned a.pos (by change x+a.P<y+a.B ∧ y+a.P<x+a.B;omega)

theorem sides (p J : Int) :
    Close a.N (a.t p+a.δ p J) (a.t (p+J)) 10 := by
  have pos := a.positive
  have h := a.j_range p
  unfold K H at h
  apply Point.terminal
    (a.aligned (x:=a.j p+J) (y:=p+J) (by unfold K H;omega))
    (a.aligned (x:=a.j p) (y:=p) (by unfold K H;omega))
  · change a.j p+J-(p+J)=a.j p-p
    omega
  rfl

theorem related (translated : a.t (a.j p+F)=a.t (a.j p))
    (offset : -3*a.H≤w-(a.j p+F) ∧ w-(a.j p+F)≤3*a.H)
    (lift : L=J-F) : Close a.N (a.δ' w L) (a.δ p J) 10 := by
  have := a.positive
  unfold H at offset
  apply Point.relative
    (a.aligned (x:=w+L) (y:=a.j p+J) (by unfold K H;omega))
    (a.aligned (x:=w) (y:=a.j p+F) (by unfold K H;omega)) _ translated rfl rfl
  change w+L-(a.j p+J)=w-(a.j p+F)
  omega

structure Contact (p c F : Int) (x y : Nat → Int) (α β : Int) where
  left : Signed a.c x a.m
  right : Signed a.c y a.m
  distance : 0≤val a.c x a.m*a.D+α ∧ val a.c x a.m*a.D+α<a.P
  bounded : -a.N<val a.c y a.m ∧ val a.c y a.m<a.N
  z : Int
  near : c-a.P≤z ∧ z≤c
  mode : Int
  arms : Angular.Arms a.D (p+F) (top a.P a.grid z) c mode
    (val a.c x a.m) (val a.c y a.m) α β

namespace Contact
variable {a} {f g : Nat → Int} {α β : Int} {i : Nat}
variable (u : a.Contact p c F f g α β)
include u

theorem placement : c=p+(val a.c f a.m*a.D+α)+F := by
  have := u.arms.left
  omega

theorem coarse :
    Close a.N (a.t (p+F)) (val a.c f a.m+val a.c g a.m) 6 := by
  have pp := a.positive
  have bound := u.distance
  have eq := u.placement
  have near := u.near
  have : 10000000*a.P≤a.B := a.large
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := a.good.close_contact a.pos (Int.dvd_refl _)
    (by change p+F+a.P<u.z+a.B ∧ u.z+a.P<p+F+a.B;omega) u.arms
  exact h

theorem terminal (hi : i<a.m) :
    Close (a.c.b i) (a.terms p F i-f i) (g i) (budget a.c a.m) := by
  have total := ((a.sides p F).trans u.coarse).mono (show 10+6≤200 by decide)
  have exact : Close (a.c.w a.m)
      (val a.c (a.digits (a.t p)) a.m+val a.c (a.digits (a.δ p F)) a.m)
      (val a.c f a.m + val a.c g a.m) 200 := by
    rw [a.t_val,a.δ_val]
    exact total
  exact terminal_digit (a.canonical _) (a.canonical _) u.left u.right exact a.bottom hi

theorem probe_range :
    let v := a.probe c (val a.c g a.m) β
    c<v ∧ -3*a.H≤v-(a.j p+F) ∧ v-(a.j p+F)≤3*a.H := by
  have d := u.distance
  have sign := u.bounded
  have fine := u.arms.rb
  have size := a.anchor_range p
  have offset := Shift.offset u.placement
    (show a.j p=p+(a.s p-p)+a.K by unfold j;omega)
    (show a.probe c (val a.c g a.m) β=c+val a.c g a.m*a.D+β+a.K from rfl)
    a.pos a.npos d sign fine (by change 0≤a.s p-p ∧ a.s p-p<a.P; omega) (show a.H=10*a.P from rfl)
  refine ⟨?_,offset⟩
  have good := Angular.Signed.join (D:=a.D) (U:=a.N) sign fine
  unfold Angular.Signed at good
  change -a.P<_ ∧ _<a.P at good
  have := a.positive
  unfold probe K H
  omega

theorem earlier (atP : a.t (p+F)=a.t p)
    (atJ : a.t (a.j p+F)=a.t (a.j p)) (lift : L=J-F) (hi : i<a.m) :
    let w := a.probe c (val a.c g a.m) β
    Close (a.c.b i) (a.terms p J i)
      (f i+(g i+a.digits (a.δ' w L) i)) (2*budget a.c a.m) := by
  have total := u.coarse
  rw [atP] at total
  have rel := a.related atJ u.probe_range.2 lift
  refine earlier_digit (a.canonical _) (a.canonical _) (a.canonical _) u.left u.right
    ?_ ?_ a.bottom hi
  · rw [a.t_val]
    exact total.mono (by decide)
  rw [a.δ'_val,a.δ_val]
  exact rel

end Contact
end Line
end GSH.Mix.Mixed
