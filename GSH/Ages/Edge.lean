module

public import GSH.Ages.Point

@[expose] public section

/-!
Both extremes of the signed core suffice to detect every
possible carry from a shift whose absolute value is < W.
The single truncated digit is already included in its order.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


namespace Core
variable (c : Core s)

def floorEdge (n : Int) := c.limb n=0
def roofEdge (n : Int) := c.limb n=c.order-1

theorem limbRange (n : Int) : Digit c.order (c.limb n) :=
  Ordinary.rem c.pos _

theorem block (n : Int) :
    0≤n%s.W+s.W*c.limb n ∧ n%s.W+s.W*c.limb n<s.C := by
  obtain ⟨l,u⟩ := c.limbRange n
  obtain ⟨a,b⟩ := Ordinary.rem s.wp n
  have p := Int.le_of_lt s.wp
  have := Int.mul_nonneg p l
  have t := Int.mul_le_mul_of_nonneg_left (show c.limb n+1≤c.order by omega) p
  rw [Int.mul_add,Int.mul_one,c.identity] at t
  omega

theorem neutral_band (n : Int) (v : Int) :
    s.C*v≤s.weight n ↔ v≤neut s n :=
  by unfold neut;rw [Int.le_ediv_iff_mul_le s.cp,Int.mul_comm]

theorem single_band (n : Int) :
    80*s.C≤s.weight n ∧ s.weight n<160*s.C ↔ 80≤neut s n ∧ neut s n<160 := by
  have := neutral_band (s:=s) n 80
  have := neutral_band (s:=s) n 160
  rw [Int.mul_comm 80,Int.mul_comm 160]
  omega

theorem minimum (n : Int) :
    s.weight n<s.W ↔ neut s n=0 ∧ c.floorEdge n := by
  have e := c.recombine n
  obtain ⟨a,b⟩ := c.block n
  obtain ⟨i,j⟩ := neutral (s:=s) n
  obtain ⟨k,m⟩ := c.limbRange n
  obtain ⟨x,y⟩ := Ordinary.rem s.wp n
  have := s.wc
  unfold floorEdge
  constructor
  · intro h
    have u : neut s n=0 := by
      have := neutral_band (s:=s) n 1
      rw [Int.mul_one] at this
      omega
    rw [u,Int.mul_zero] at e
    refine ⟨u,?_⟩
    by_cases p : c.limb n=0
    · exact p
    have t := Int.mul_le_mul_of_nonneg_left (show 1≤c.limb n by omega) (Int.le_of_lt s.wp)
    rw [Int.mul_one] at t;omega
  · rintro ⟨h,g⟩
    rw [h,g,Int.mul_zero,Int.mul_zero] at e
    omega

theorem maximum (n : Int) :
    s.M-s.W≤s.weight n ↔ neut s n=999 ∧ c.roofEdge n := by
  have e := c.recombine n
  obtain ⟨i,j⟩ := neutral (s:=s) n
  obtain ⟨k,m⟩ := c.limbRange n
  obtain ⟨x,y⟩ := Ordinary.rem s.wp n
  have := s.wc
  have := s.gate.middle
  unfold roofEdge
  constructor
  · intro h
    have u : neut s n=999 := by
      have := neutral_band (s:=s) n 999
      rw [Int.mul_comm s.C 999] at this;omega
    rw [u,Int.mul_comm s.C 999] at e
    refine ⟨u,?_⟩
    by_cases p : c.limb n=c.order-1
    · exact p
    have t := Int.mul_le_mul_of_nonneg_left (show c.limb n+2≤c.order by omega)
        (Int.le_of_lt s.wp)
    rw [Int.mul_add,Int.mul_comm _ 2,c.identity] at t;omega
  · rintro ⟨h,g⟩
    rw [h,g,Int.mul_sub,Int.mul_one,c.identity,Int.mul_comm s.C 999] at e
    omega

theorem tiny (n : Int) (l : 0≤r) (h : r<s.W) :
    s.weight n=s.M-20*s.C+r ↔ neut s n=980 ∧ c.floorEdge n ∧ n%s.W=r := by
  have e := c.recombine n
  obtain ⟨i,j⟩ := neutral (s:=s) n
  obtain ⟨k,m⟩ := c.limbRange n
  obtain ⟨x,y⟩ := Ordinary.rem s.wp n
  have := s.wc
  have := s.gate.middle
  unfold floorEdge
  constructor
  · intro f
    have u : neut s n=980 := by
      have := neutral_band (s:=s) n 980
      have := neutral_band (s:=s) n 981
      rw [Int.mul_comm s.C 981] at this;omega
    rw [u,Int.mul_comm s.C 980] at e
    by_cases p : c.limb n=0
    · rw [p,Int.mul_zero] at e;omega
    have t := Int.mul_le_mul_of_nonneg_left (show 1≤c.limb n by omega)
        (Int.le_of_lt s.wp)
    rw [Int.mul_one] at t;omega
  · rintro ⟨h,g,a⟩
    rw [h,g,Int.mul_zero,Int.mul_comm s.C 980] at e
    omega

end Core
end GSH.Counter

