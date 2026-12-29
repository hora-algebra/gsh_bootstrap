module

public import GSH.Counter.Tiny

@[expose] public section

/-!
Short literal codes, long-record codes and the two central
colors. The record alphabet and progression modulus B are
given first. The bottom modulus W is chosen later and can
be a multiple of any additional prescribed periods.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mix Mix.Residues
variable {I : Type} {B Y X W : Int}

structure Bottom (I : Type) (B Y X : Int) where
  T : Int
  codeMod : Int
  name : I → Int
  bp : 0<B
  yn : 0≤Y
  xn : 0≤X
  large : 1000*(B+Y+X+1)≤T
  center : 4*(T/4)=T
  div : B∣T
  cop : Coprime T codeMod
  valid : ∀ i, X<name i ∧ name i<codeMod-1
  distinct : ∀ i j, name i=name j → i=j
  room : X+1<codeMod

theorem bottom (h : Listed I) (pb : 0<B) (py : 0≤Y) (px : 0≤X) :
    Nonempty (Bottom I B Y X) := by
  obtain ⟨l,e⟩ := h
  obtain ⟨f,g,k⟩ := Keys.numbering l
  let T := 4000*((X+Y+1)*B)
  have room : 1000*(B+Y+X+1)≤T := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1≤B by omega) (show 0≤X+Y+1 by omega)
    have u := Int.mul_le_mul_of_nonneg_right (show 1≤X+Y+1 by omega) (Int.le_of_lt pb)
    rw [Int.mul_one] at h
    rw [Int.one_mul] at u
    unfold T;omega
  obtain ⟨M,m,_,c⟩ := Pilot.larger (show 0<T by omega) (X+l.length+2)
  refine ⟨⟨T,M,fun i => X+1+f i,pb,py,px,room,?_,?_,c,?_,?_,by omega⟩⟩
  · unfold T;omega
  · exact Int.dvd_trans (Int.dvd_mul_left ..) (Int.dvd_mul_left ..)
  · intro i
    have := g i (e i)
    omega
  · intro i j a
    exact k i j (e i) (e j) (by omega)

namespace Bottom
variable (r₀ : Bottom I B Y X)

def size := r₀.T*r₀.codeMod
def long (i : I) (x : Int) := x%r₀.codeMod=r₀.name i
def band (v : Int) := r₀.T≤8*(v%r₀.T) ∧ 8*(v%r₀.T)≤5*r₀.T

theorem tp : 0<r₀.T := by
  have := r₀.bp;have := r₀.yn;have := r₀.xn;have := r₀.large;omega
theorem cp : 0<r₀.codeMod := by have := r₀.xn;have := r₀.room;omega
theorem sp : 0<r₀.size := Int.mul_pos r₀.tp r₀.cp
theorem tdiv : r₀.T∣r₀.size := Int.dvd_mul_right ..
theorem cdiv : r₀.codeMod∣r₀.size := Int.dvd_mul_left ..
theorem bdiv : B∣r₀.size := Int.dvd_trans r₀.div r₀.tdiv
theorem separated {i : I} (h : -1≤x) (s : x≤X) :
    ¬r₀.long i x := by
  have := r₀.valid i
  have := r₀.room
  have := r₀.xn
  unfold long
  by_cases a : x= -1
  · rw [←Int.add_emod_right x r₀.codeMod,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem unique {i j : I} (h : r₀.long i x) (k : r₀.long j x) : i=j :=
  r₀.distinct i j (h.symm.trans k)

theorem safe (h : r₀.band y) : Y<y%r₀.T := by
  have := r₀.large;have := r₀.bp; have := r₀.xn;have := r₀.yn
  unfold band at h;omega

theorem width (extra : Int) (p : 0<extra) (k : Int) :
    ∃ W, k<W ∧ 0<W ∧ r₀.size∣W ∧ extra∣W := by
  let a := max 1 (k+1)
  let b := r₀.size*extra
  have t : 0<b := Int.mul_pos r₀.sp p
  have u := Int.mul_le_mul_of_nonneg_left (show 1≤b by omega) (show 0≤a by unfold a;omega)
  rw [Int.mul_one] at u
  refine ⟨a*b,by unfold a at *;omega,Int.mul_pos (by unfold a;omega) t,?_,?_⟩
  · exact Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_mul_left ..)
  · exact Int.dvd_trans (Int.dvd_mul_left ..) (Int.dvd_mul_left ..)

end Bottom
end GSH.Counter

