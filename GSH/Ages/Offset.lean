module

public import GSH.Ages.Edge

@[expose] public section

/-!
The neutral digit, the two extreme checks and the bottom
residue determine the change of comparison index for every
requested offset. The checksum is needed only on the right.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

namespace Core
variable (c : Core s)

def edgeCarry (b w δ : Int) (lo hi : Bool) :=
  if b=0 ∧ lo=true ∧ w+δ<0 then (-1:Int)
  else if b=999 ∧ hi=true ∧ s.W≤w+δ then (1:Int)
  else (0:Int)

def carry (n δ : Int) :=
  edgeCarry (s:=s) (neut s n) (n%s.W) δ
    (decide (c.limb n=0)) (decide (c.limb n=c.order-1))

theorem neg (n : Int) (l : -s.W<t) :
    s.weight n+t<0 ↔ neut s n=0 ∧ c.limb n=0 ∧ n%s.W+t<0 := by
  have e := c.recombine n
  constructor
  · intro h
    obtain ⟨b,f⟩ := (c.minimum n).mp (by omega)
    unfold floorEdge at f
    rw [f,b,Int.mul_zero,Int.mul_zero] at e;omega
  · rintro ⟨b,f,h⟩
    rw [f,b,Int.mul_zero,Int.mul_zero] at e;omega

theorem over (n : Int) (u : t<s.W) :
    s.M≤s.weight n+t ↔ neut s n=999 ∧ c.limb n=c.order-1 ∧ s.W≤n%s.W+t := by
  have e := c.recombine n
  have := s.gate.middle
  constructor
  · intro h
    obtain ⟨b,f⟩ := (c.maximum n).mp (by omega)
    unfold roofEdge at f
    rw [f,b,Int.mul_sub,Int.mul_one,c.identity,Int.mul_comm s.C 999] at e;omega
  · rintro ⟨b,f,h⟩
    rw [f,b,Int.mul_sub,Int.mul_one,c.identity,Int.mul_comm s.C 999] at e;omega

theorem exactCarry (n : Int) (l : -s.W<t) (u : t<s.W) :
    c.carry n t=(s.weight n+t)/s.M := by
  have := s.wc
  have := s.cp
  have := s.gate.middle
  obtain ⟨a,b⟩ := s.remainder n
  simp only [carry,edgeCarry,decide_eq_true_eq,←c.neg n l,←c.over n u]
  split
  · symm
    apply Int.le_antisymm
    · rw [Int.ediv_le_iff_le_mul s.mp]; omega
    · rw [Int.le_ediv_iff_mul_le s.mp]; omega
  · split
    · symm
      apply Int.le_antisymm
      · rw [Int.ediv_le_iff_le_mul s.mp]; omega
      · rw [Int.le_ediv_iff_mul_le s.mp]; omega
    · exact (Int.ediv_eq_zero_of_lt (by omega) (by omega)).symm

def move (s : Scale) (δ check carry : Int) :=
  (check-10*δ+(10*s.M+1)*carry)/s.Q

theorem offset (n : Int) (l : -s.W<t) (u : t<s.W) :
    s.index (n+t)=s.index n+move s t (s.check n) (c.carry n t) := by
  have m := Int.emod_add_mul_ediv (s.weight n+t) s.M
  rw [←c.exactCarry n l u] at m
  have w : s.weight n+s.M*s.stack n=n-20*s.C := Int.emod_add_mul_ediv ..
  have d : (n+t)-20*s.C=s.weight n+t+s.M*s.stack n := by omega
  have q : s.delta (n+t)=(s.check n-10*t+(10*s.M+1)*c.carry n t)+s.Q*s.index n := by
    have h : s.check n+s.Q*s.index n=s.stack n-10*s.weight n-s.Q/2 := Int.emod_add_mul_ediv ..
    rw [Scale.delta,Scale.stack,Scale.weight,d,Int.add_mul_emod_self_left,
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.mp),←c.exactCarry n l u,
      Int.add_mul,Int.one_mul,Int.mul_assoc]
    omega
  rw [Scale.index,q,Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.qp),Int.add_comm]
  rfl

end Core
end GSH.Counter

