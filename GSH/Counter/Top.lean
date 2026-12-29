module

public import GSH.Counter.Scale

@[expose] public section

/-!
Translation by whole pads. The base and number of turns are
exact. Keeping the signed top count through the very last
conversion avoids losing the exceptional residue Z−1.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

namespace Scale
variable (s : Scale)

theorem shifted (n k : Int) :
    s.index (n+s.step*k)=s.index n+k := by
  have b : s.index (n+s.step*k)+1=s.index n+1+k := s.gate.pad n k
  omega

theorem offset (n k : Int) :
    s.index (n+s.base*k)=s.index n+s.J*k ∧
    s.theta (n+s.base*k)=s.theta n+k := by
  have a : s.index (n+s.base*k)=s.index n+s.J*k := by
    rw [base,Int.mul_assoc,s.shifted]
  exact ⟨a,by unfold theta;rw [a,Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.compPos)]⟩

theorem padStep (n k : Int) :
    s.index (n+k*s.period)=s.index n+s.J*(k*s.Z) ∧
    s.theta (n+k*s.period)=s.theta n+k*s.Z := by
  rw [period,←Int.mul_assoc,Int.mul_comm (k*s.Z)]
  exact s.offset n _

theorem stageStep (n k : Int) :
    s.stage (n+k*s.period)=s.stage n := by
  rw [stage,(s.padStep _ _).2,Int.add_mul_emod_self_right];rfl

theorem reduce (n : Int) :
    s.theta n=s.theta (n%s.period)+n/s.period*s.Z := by
  have := (s.padStep (n%s.period) (n/s.period)).2
  rwa [Int.mul_comm (n/s.period) s.period, Int.emod_add_mul_ediv] at this

theorem stage_mod (n : Int) : s.stage n=s.stage (n%s.period) := by
  rw [stage,s.reduce n,Int.add_mul_emod_self_right];rfl

theorem softRange (n : Int) (nn : 0≤n) (w : n<1505*s.base) :
    s.stage n≤2000 ∨ s.stage n+1=s.Z := by
  have lo := s.nearZero nn
  have hi : s.theta n<1505 :=
    Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt (s.bounds n).1 w) (Int.le_of_lt s.basePos)
  have := s.zp
  by_cases nonneg : 0≤s.theta n
  · left
    rw [stage,Int.emod_eq_of_lt nonneg (by omega)]
    omega
  right
  have e : s.theta n=s.Z-1+(-1)*s.Z := by rw [Int.neg_mul,Int.one_mul];omega
  rw [stage,e,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem kept (n : Int) (nn : 0≤n) (_h : 90≤s.stage n) (u : s.stage n≤s.Z-11) :
    s.theta (n%s.period)=s.stage n ∧ s.stage n≤s.theta n ∧
    s.stage n*s.base≤n%s.period := by
  have lo := s.nearZero (Int.emod_nonneg n (Int.ne_of_gt s.periodPos))
  have r := s.bounds (n%s.period)
  have ult := Int.emod_lt_of_pos n s.periodPos
  have hi : s.theta (n%s.period)<s.Z :=
    Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt r.1 ult) (Int.le_of_lt s.basePos)
  have m : s.stage n=s.theta (n%s.period) := by
    rw [stage_mod,stage]
    by_cases v : 0≤s.theta (n%s.period)
    · exact Int.emod_eq_of_lt v hi
    have p := s.turns
    have e : s.theta (n%s.period)=s.Z-1+(-1)*s.Z := by rw [Int.neg_mul,Int.one_mul];omega
    rw [stage_mod,stage,e,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by omega)] at u
    omega
  have b := Int.mul_nonneg (Int.ediv_nonneg nn (Int.le_of_lt s.periodPos))
    (Int.le_of_lt s.turns)
  rw [m]
  exact ⟨rfl,by rw [s.reduce n];omega,r.1⟩

end Scale
end GSH.Counter
