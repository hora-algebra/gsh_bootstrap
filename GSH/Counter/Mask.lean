module

public import GSH.Counter.Bases

@[expose] public section

/-!
The numerical shift in letters can include an arbitrary
intra-copy displacement and a signed pre-origin correction.
The two inequalities are strict for every value of q>0.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mix Mix.Residues
variable {I : Type} {B Y X W : Int}

theorem placement_mask {q δ : Int} (pq : 0<q) (lp : -X≤δ) (up : δ≤X)
    (l : X<ξ) (h : ξ<W-X) :
    -(q*W)<q*liftL true W ξ+δ ∧ q*liftL true W ξ+δ<0 ∧
    0<q*liftL false W ξ+δ ∧ q*liftL false W ξ+δ<q*W := by
  have := Int.mul_le_mul_of_nonneg_right (show 1≤q by omega) (show 0≤ξ by omega)
  have := Int.mul_le_mul_of_nonneg_right (show 1≤q by omega) (show 0≤W-ξ by omega)
  simp only [Int.mul_sub,Int.one_mul] at *
  simp only [liftL,Bool.false_eq_true,↓reduceIte,Int.mul_sub]
  omega

structure Core (s : Scale) where
  order : Int
  pos : 0<order
  identity : s.W*order=s.C

namespace Core
variable (c : Core s)

def lower (s : Scale) (p : Bool) (ξ a i : Int) := liftL p s.W ξ+s.W*a+s.C*i
def upper (s : Scale) (p : Bool) (η b j : Int) := liftR p s.W η+s.W*b+s.C*j

theorem strict {p : Bool} (seed : Seed p s.W n ξ)
    (ha : 1≤a) (hi : a<c.order) :
    Digit s.C (lower (s:=s) p ξ a 0) := by
  have m := Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt s.wp)
  have u := Int.mul_le_mul_of_nonneg_left (show a+1≤c.order by omega) (Int.le_of_lt s.wp)
  rw [Int.mul_add,Int.mul_one,c.identity] at u
  rw [Int.mul_one] at m
  obtain ⟨l,r,_⟩ := seed.bounds
  unfold lower Digit
  rw [Int.mul_zero]
  omega

theorem normal {p : Bool} (seed : Seed p s.W n ξ)
    (ha : 1≤a) (hi : a<c.order) :
    100*s.C≤lower (s:=s) p ξ a 100 ∧ lower (s:=s) p ξ a 100<101*s.C := by
  obtain ⟨l,h⟩ := c.strict seed ha hi
  unfold lower at *
  rw [Int.mul_comm s.C 100]
  rw [Int.mul_zero] at l h
  omega

def limb (n : Int) := (n/s.W)%c.order
def neut (s : Scale) (n : Int) := (s.weight n)/s.C

theorem neutral (n : Int) : Digit 1000 (neut s n) := by
  have := s.gate.middle
  obtain ⟨l,r⟩ := s.remainder n
  unfold neut Digit
  constructor
  · exact Int.ediv_nonneg l (Int.le_of_lt s.cp)
  · rw [Int.ediv_lt_iff_lt_mul s.cp];omega

theorem recombine (n : Int) :
    n%s.W+s.W*c.limb n+s.C*neut s n=s.weight n := by
  have r : s.weight n%s.C=n%s.C := by
    rw [Scale.weight,Int.emod_emod_of_dvd _ s.bottom,Int.sub_mul_emod_self_right]
  have h := Int.emod_add_mul_ediv (s.weight n) s.C
  rw [r] at h
  have g : n%s.W+s.W*c.limb n=n%s.C := by
    have m := Int.emod_add_mul_ediv n s.W
    have u : c.limb n+c.order*(n/s.W/c.order)=n/s.W := Int.emod_add_mul_ediv ..
    rw [←u,Int.mul_add,←Int.mul_assoc,c.identity,←Int.add_assoc] at m
    obtain ⟨a,b⟩ := Ordinary.rem s.wp n
    have d : Digit c.order (c.limb n) := Ordinary.rem c.pos _
    have t := Int.mul_le_mul_of_nonneg_left (show c.limb n+1≤c.order by have := d.2;omega)
        (Int.le_of_lt s.wp)
    rw [Int.mul_add,Int.mul_one,c.identity] at t
    have v := Int.mul_nonneg (Int.le_of_lt s.wp) d.1
    exact ((Int.ediv_emod_unique (q:=n/s.W/c.order) s.cp).mpr
      ⟨m, by omega,by omega⟩).2.symm
  rw [g]
  exact h

end Core
end GSH.Counter

