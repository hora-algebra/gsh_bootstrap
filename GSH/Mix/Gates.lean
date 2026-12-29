module

public import GSH.Mix.Cyclic

@[expose] public section

/-!
The numerical implications behind the small-terminal gate (§15).
All input integers, counts and intermediate quotients may have signs.
-/

set_option autoImplicit false
namespace GSH.Mix.Gates
open GSH.Mix.Carry

variable {a b c d e k u v w x y z t T M Q : Int}

theorem divide_move (p : 0<d) (lo : -(k*d) ≤ u-v) (hi : u-v ≤ k*d) :
    -k ≤ u/d-v/d ∧ u/d-v/d ≤ k := by
  have hu := Int.mul_ediv_add_emod u d
  have hv := Int.mul_ediv_add_emod v d
  have lu := Int.emod_nonneg u (Int.ne_of_gt p)
  have lv := Int.emod_nonneg v (Int.ne_of_gt p)
  have ru := Int.emod_lt_of_pos u p
  have rv := Int.emod_lt_of_pos v p
  have lower : v/d-k ≤ u/d := by
    rw [Int.le_ediv_iff_mul_le p,Int.sub_mul,Int.mul_comm (v/d)]
    omega
  have upper : u/d-k ≤ v/d := by
    rw [Int.le_ediv_iff_mul_le p,Int.sub_mul,Int.mul_comm (u/d)]
    omega
  omega

theorem divide_small (p : 0<d) (lo : -k ≤ u-v) (hi : u-v ≤ k) :
    -k ≤ u/d-v/d ∧ u/d-v/d ≤ k := by
  have sz := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show 0 ≤ k by omega)
  rw [Int.mul_one] at sz
  exact divide_move p (by omega) (by omega)

theorem floor_sum (p : 0<d) (u v : Int) :
    u/d+v/d ≤ (u+v)/d ∧ (u+v)/d ≤ u/d+v/d+1 := by
  have hu := Int.mul_ediv_add_emod u d
  have hv := Int.mul_ediv_add_emod v d
  have lu := Int.emod_nonneg u (Int.ne_of_gt p)
  have lv := Int.emod_nonneg v (Int.ne_of_gt p)
  have ru := Int.emod_lt_of_pos u p
  have rv := Int.emod_lt_of_pos v p
  rw [Int.le_ediv_iff_mul_le p,Int.ediv_le_iff_le_mul p]
  simp only [Int.add_mul,Int.one_mul,Int.mul_comm (u/d) d,Int.mul_comm (v/d) d]
  omega

theorem nested_floor (pm : 0<M) (pq : 0<Q) (x : Int) :
    (x/M)/Q = x/(M*Q) := by
  have h : ∀ z, z ≤ (x/M)/Q ↔ z ≤ x/(M*Q) := by
    intro z
    rw [Int.le_ediv_iff_mul_le pq,Int.le_ediv_iff_mul_le pm,
        Int.le_ediv_iff_mul_le (Int.mul_pos pm pq),Int.mul_assoc,Int.mul_comm Q M]
  exact Int.le_antisymm ((h _).mp (Int.le_refl _)) ((h _).mpr (Int.le_refl _))

structure Digit where
  weight : Int
  radix : Int
  pos : 0 < weight

namespace Digit
variable (a : Digit)
def read (x : Int) := (x/a.weight)%a.radix

theorem drift (lo : -k ≤ x-y) (hi : x-y ≤ k) :
    Close a.radix (a.read x) (a.read y) k := by
  obtain ⟨l,h⟩ := divide_small a.pos lo hi
  exact (Close.near l h).repL.repR

theorem sum (lo : -k ≤ x-y-z) (hi : x-y-z ≤ k) :
    Close a.radix (a.read x) (a.read y + a.read z) (k+1) := by
  have mov := divide_small a.pos (k := k) (u := x) (v := y+z) (by omega) (by omega)
  have one := floor_sum a.pos y z
  have ap : Close a.radix (x/a.weight) (y/a.weight+z/a.weight) (k+1) :=
    Close.near (by omega) (by omega)
  have e := (Close.rep (y/a.weight) a.radix).add (Close.rep (z/a.weight) a.radix)
  simpa [read] using ap.repL.trans e

def test (F : Int → Prop) (x r : Int) := ∃ f, F f ∧ Close a.radix (a.read x) f r

theorem pass {F : Int → Prop} {r s : Int} (hx : a.test F x r)
    (lo : -k ≤ y-x) (hi : y-x ≤ k) (budget : k+r ≤ s) :
    a.test F y s := by
  obtain ⟨w,hw,cl⟩ := hx
  exact ⟨w,hw,((a.drift lo hi).trans cl).mono budget⟩
end Digit

structure Gate where
  D : Int
  pos : 0<D
  start : Int
  G : Int → Int
  offset : ∀ x, 0 ≤ G x - (x-start)/D ∧ G x - (x-start)/D ≤ 1

namespace Gate
variable (g : Gate) (a : Digit) {F F₀ : Int → Prop}

def R (x : Int) := (x-g.start)/g.D

theorem near (lo : -g.D ≤ x-y) (hi : x-y ≤ g.D) :
    -1 ≤ g.R x-g.R y ∧ g.R x-g.R y ≤ 1 := by
  exact divide_move (u := x-g.start) (v := y-g.start) g.pos (by omega) (by omega)

theorem approx (lo : -g.D ≤ v-u-y) (hi : v-u-y ≤ g.D) :
    (-2 ≤ g.R v-g.R u-y/g.D ∧ g.R v-g.R u-y/g.D ≤ 2) ∧
    (-3 ≤ g.G v-g.G u-y/g.D ∧ g.G v-g.G u-y/g.D ≤ 3) := by
  have move := g.near (x := v) (y := u+y) (by omega) (by omega)
  have plus := floor_sum g.pos (u-g.start) y
  rw [show u-g.start+y=u+y-g.start by omega] at plus
  have go := g.offset v
  have gu := g.offset u
  unfold R at move ⊢
  omega

theorem ordinary_reject (active : a.test F (g.G u) 6)
    (lo : -g.D ≤ v-u) (hi : v-u ≤ g.D) :
    a.test F (g.R v) 12 := by
  have shift := g.near lo hi
  have bound : 0 ≤ g.G u-g.R u ∧ g.G u-g.R u ≤ 1 := g.offset _
  exact a.pass (k := 2) active (by omega) (by omega) (by decide)

theorem ordinary_backup (lost : a.test F (g.R v) 12)
    (lo : -g.D ≤ y-v) (hi : y-v ≤ g.D) :
    a.test F (g.R y) 14 := by
  obtain ⟨l,h⟩ := g.near lo hi
  exact a.pass lost l h (by decide)

def difference (F F₀ : Int → Prop) (t : Int) :=
  ∃ u v, F u ∧ F₀ v ∧ t=u-v

theorem positive_reject (active : a.test F (g.G v) 6)
    (digit : F₀ (a.read (g.G u)))
    (lo : -g.D ≤ v-u-y) (hi : v-u-y ≤ g.D) :
    a.test (difference F F₀) (y/g.D) 15 := by
  obtain ⟨f,hf,actual⟩ := active
  obtain ⟨l,h⟩ := (g.approx lo hi).2
  have tested := (a.sum l h).symm.trans actual
  obtain ⟨i,lb,ub⟩ := tested
  refine ⟨f-a.read (g.G u),⟨f,a.read (g.G u),hf,digit,rfl⟩,?_⟩
  exact ⟨i,by omega,by omega⟩

theorem positive_backup (split : x+y=v)
    (free : a.read (g.G x)=0)
    (lost : a.test (difference F (fun k => k=0)) (y/g.D) 15) :
    a.test F (g.R v) 19 := by
  obtain ⟨t,⟨f,k,hf,hk,h⟩,hit⟩ := lost
  have k0 : k=0 := hk
  rw [h,k0,Int.sub_zero] at hit
  obtain ⟨l,u⟩ := (g.approx (v := v) (u := x) (y := y) (by have := g.pos; omega)
       (by have := g.pos; omega)).1
  have range : 0 ≤ g.G x-g.R x ∧ g.G x-g.R x ≤ 1 := g.offset x
  have low := a.drift (k := 1) (x := g.R x) (y := g.G x) (by omega) (by omega)
  rw [free] at low
  have high := low.add hit
  rw [Int.zero_add] at high
  exact ⟨f,hf,((a.sum l u).trans high).mono (by decide)⟩

theorem backup_band (near : a.test F (g.R v) 19)
    (lo : -g.D ≤ y-v) (hi : y-v ≤ g.D) :
    a.test F (g.R y) 21 := by
  obtain ⟨l,h⟩ := g.near lo hi
  exact a.pass near l h (by decide)

end Gate


/-- The integer scales of §9.3. -/
structure Core (C M Q : Int) : Prop where
  pos : 0<C
  middle : M=1000*C
  high : Q=1000*M

variable {C A J δ : Int}

def canonical (C M Q x : Int) :=
  ((x-20*C)/M - 10*((x-20*C)%M) - Q/2)/Q+1

namespace Core
variable (g : Core C M Q)
include g

theorem mp : 0<M := by have := g.pos; have := g.middle; omega
theorem qp : 0<Q := by have := g.mp; have := g.high; omega

theorem adjust (x : Int) :
    canonical C M Q x =
      ((x-20*C)/M - 10*((x-20*C)%M) + Q/2)/Q := by
  have large := g.high
  let y := (x-20*C)/M - 10*((x-20*C)%M)
  have eq : y+Q/2 = y-Q/2+1*Q := by rw [Int.one_mul]; omega
  change (y-Q/2)/Q+1=(y+Q/2)/Q
  rw [eq,Int.add_mul_ediv_right _ _ (Int.ne_of_gt g.qp)]

/-- Equation (9.11), without restrictions on the count. -/
theorem side (x : Int) :
    0 ≤ canonical C M Q x - (x-10*C)/(M*Q) ∧
    canonical C M Q x - (x-10*C)/(M*Q) ≤ 1 := by
  have mp := g.mp
  have qp := g.qp
  have a := g.middle
  have b := g.high
  have mv := divide_move (k := 1) (u := x-10*C) (v := x-20*C) mp
     (by omega) (by omega)
  have l := Int.emod_nonneg (x-20*C) (Int.ne_of_gt mp)
  have h := Int.emod_lt_of_pos (x-20*C) mp
  let u := (x-20*C)/M - 10*((x-20*C)%M) + Q/2
  let v := (x-10*C)/M
  have lo : v≤u := by unfold v u; omega
  have hi : u-v ≤ 1*Q := by unfold v u; omega
  have low := Int.ediv_le_ediv qp lo
  have up := divide_move qp (by omega) hi
  rw [g.adjust,←nested_floor mp qp]
  exact ⟨by exact Int.sub_nonneg_of_le low,up.2⟩

/-- Equation (9.12) also covers the exceptional A=0 alternative.
The permitted shift bound here is slightly wider than required. -/
theorem stable (x : Int) (age : x=10*C+u+M*A+M*Q*J)
    (body : 0≤u ∧ u<C) (casesA : A=10*u ∨ A=0)
    (error : -C≤δ ∧ δ≤C) :
    canonical C M Q (x+δ) = J := by
  have mp := g.mp
  have qp := g.qp
  have a := g.middle
  have b := g.high
  let t := M+u-10*C+δ
  have small : 0≤t ∧ t<M := by unfold t; omega
  have exactCoord : (x+δ-20*C)/M = A-1+Q*J ∧
       (x+δ-20*C)%M = t := by
    apply (Int.ediv_emod_unique mp).mpr
    refine ⟨?_,small⟩
    unfold t
    rw [age]
    grind
  have interval : 0≤A-1-10*t+Q/2 ∧ A-1-10*t+Q/2<Q := by omega
  rw [g.adjust,exactCoord.1,exactCoord.2,
      show A-1+Q*J-10*t+Q/2=A-1-10*t+Q/2+Q*J by omega,
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt qp),
      Int.ediv_eq_zero_of_lt interval.1 interval.2,Int.zero_add]

def asGate (g : Core C M Q) : Gate where
  D := M*Q
  pos := Int.mul_pos g.mp g.qp
  start := 10*C
  G := canonical C M Q
  offset := g.side

end Core


def Center (T x : Int) := 4*x = T ∨ 2*x=T

/-- A color comparison sees the correct endpoint on a genuine terminal,
and an ordinary earlier right sees the same comparison with more slack. -/
theorem real_color (room : 1000*k ≤ T) (shift : -k ≤ v-x ∧ v-x ≤ k)
    (given : Close T x a (T/1000)) :
    Close T v a (T/100) := by
  exact ((Close.near shift.1 shift.2).trans given).mono (by omega)

theorem ordinary_color (room : 1000*k ≤ T) (shift : -k ≤ v-x ∧ v-x ≤ k)
    (given : Close T x a (T/100)) :
    Close T v a (T/50) :=
  ((Close.near shift.1 shift.2).trans given).mono (by omega)

/-- Difference and cancellation at a positive lift. -/
theorem positive_color (room : 1000*k ≤ T) (shift : -k ≤ v-x-y ∧ v-x-y ≤ k)
    (origin : Close T v a (T/100)) (known : Close T x b (T/1000)) :
    Close T y (a-b) (T/50) := by
  have near : Close T y (v-x) k := Close.near (by omega) (by omega)
  exact (near.trans (origin.sub known)).mono (by omega)

theorem color_backup (eq : x+y=v)
    (known : Close T x b (T/1000))
    (lost : Close T y (a-b) (T/50)) :
    Close T v a (T/30) := by
  have joint := known.add lost
  rw [eq,show b+(a-b)=a by omega] at joint
  have := known.radius
  exact joint.mono (by omega)

/-- The age of every nearby extra right lies in the P residue band. -/
theorem safe_band (center : Center T a) (pos : 0<T) (room : 1000*k ≤ T)
    (near : Close T v a (T/30)) (range : -k ≤ y-v ∧ y-v ≤ k) :
    T ≤ 8*(y%T) ∧ 8*(y%T) ≤ 5*T := by
  obtain ⟨i,l,h⟩ := (Close.near range.1 range.2).trans near
  unfold Center at center
  have lo : 0 ≤ y+i*T := by omega
  have hi : y+i*T < T := by omega
  rw [←Int.add_mul_emod_self_right y i T,Int.emod_eq_of_lt lo hi]
  omega

theorem every_class {B : Int} (pB : 0<B) (space : 1000*B ≤ T)
    (center : Center T a) (z : Int) :
    ∃ x, x%B=z%B ∧ T ≤ 5*x ∧ 5*x≤4*T ∧ Close T x a (T/1000) := by
  let x := a+(z-a)%B
  have low := Int.emod_nonneg (z-a) (Int.ne_of_gt pB)
  have high := Int.emod_lt_of_pos (z-a) pB
  unfold Center at center
  have eq : x%B=z%B := by
    unfold x
    rw [Int.add_emod_emod,show a+(z-a)=z by omega]
  refine ⟨x,eq,?_,?_,Close.near ?_ ?_⟩ <;> unfold x <;> omega

/-- One of the two color centers works for every congruence
prescribed within its allowed color window. -/
theorem universal_color {a b n : Int} (p : 0<T) (room : 1000*k ≤ T)
    (first : 4*a=T) (second : 2*b=T) :
    (∀ x, Close T x a (T/1000) → k < (n-x)%T) ∨
    (∀ y, Close T y b (T/1000) → k < (n-y)%T) := by
  have single : ∀ u x, Close T x u (T/1000) → (n-x)%T≤k →
      Close T n u (k+T/1000) := by
    intro u x near low
    have p0 := Int.emod_nonneg (n-x) (Int.ne_of_gt p)
    have ep : Close T (n-x) 0 k :=
      Close.widenL (Close.near (by omega) (by omega))
    have e := ep.add near
    rwa [show n-x+x=n by omega,Int.zero_add] at e
  by_cases bad : ∃ x, Close T x a (T/1000) ∧ (n-x)%T≤k
  · right
    obtain ⟨x,hx,bad⟩ := bad
    intro y hy
    by_cases no : (n-y)%T≤k
    · obtain ⟨j,l,h⟩ := (single b y hy no).symm.trans (single a x hx bad)
      by_cases nonneg : 0≤j
      · have := Int.mul_nonneg nonneg (Int.le_of_lt p)
        omega
      · have := Int.mul_le_mul_of_nonneg_right (show j ≤ -1 by omega)
           (Int.le_of_lt p)
        rw [Int.neg_mul,Int.one_mul] at this
        omega
    · omega
  · left
    intro x hx
    have : ¬(n-x)%T≤k := fun h => bad ⟨x,hx,h⟩
    omega

end GSH.Mix.Gates

