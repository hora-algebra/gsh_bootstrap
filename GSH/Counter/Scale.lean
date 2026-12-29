module

public import GSH.Mix.GateFlow
public import GSH.Pilot.Positive

@[expose] public section

/-!
Canonical count coordinates. The four independent positive
integers are the signed core order C, the comparison product J,
the number of turns Z and the distinguished lower modulus W.
-/
set_option autoImplicit false
namespace GSH.Counter

structure Scale where
  W : Int
  C : Int
  J : Int
  Z : Int
  wp : 0<W
  cp : 0<C
  core : W∣C
  jp : 10≤J
  zp : 10000000≤Z

namespace Scale
variable (s : Scale)

def M := 1000*s.C
def Q := 1000*s.M
def step := s.M*s.Q
def base := s.step*s.J
def period := s.Z*s.base

def weight (n : Int) := (n-20*s.C)%s.M
def stack (n : Int) := (n-20*s.C)/s.M
def delta (n : Int) := s.stack n-10*s.weight n-s.Q/2
def check (n : Int) := s.delta n%s.Q
def index (n : Int) := s.delta n/s.Q
def theta (n : Int) := s.index n/s.J
def stage (n : Int) := s.theta n%s.Z
def comparison (n : Int) := s.index n%s.J

theorem wc : s.W≤s.C := Int.le_of_dvd s.cp s.core
theorem gate : Mix.Gates.Core s.C s.M s.Q := ⟨s.cp,rfl,rfl⟩
theorem mp : 0<s.M := s.gate.mp
theorem qp : 0<s.Q := s.gate.qp
theorem stepPos : 0<s.step := Int.mul_pos s.mp s.qp
theorem compPos : 0<s.J := by have := s.jp;omega
theorem turns : 0<s.Z := by have := s.zp;omega
theorem basePos : 0<s.base := Int.mul_pos s.stepPos s.compPos
theorem periodPos : 0<s.period := Int.mul_pos s.turns s.basePos
theorem bottom : s.C∣s.M := Int.dvd_mul_left ..
theorem center : s.M∣s.step := Int.dvd_mul_right ..
theorem units : s.step∣s.base := Int.dvd_mul_right ..
theorem pad : s.base∣s.period := Int.dvd_mul_left ..
theorem residue : s.C∣s.period :=
  Int.dvd_trans (Int.dvd_trans s.bottom s.center) (Int.dvd_trans s.units s.pad)
theorem controls : s.W∣s.period := Int.dvd_trans s.core s.residue
theorem fixed (n : Int) : s.index n+1=Mix.Gates.canonical s.C s.M s.Q n := rfl

theorem remainder (n : Int) : Digit s.M (s.weight n) := Ordinary.rem s.mp _
theorem phase (n : Int) : Digit s.Q (s.check n) := Ordinary.rem s.qp _
theorem comparable (n : Int) : Digit s.J (s.comparison n) := Ordinary.rem s.compPos _
theorem cyclic (n : Int) : Digit s.Z (s.stage n) := Ordinary.rem s.turns _

theorem recover (n : Int) :
    n=20*s.C+s.weight n+s.M*(10*s.weight n+s.Q/2+s.check n)+s.step*s.index n := by
  have h : s.weight n+s.M*s.stack n=n-20*s.C := Int.emod_add_mul_ediv ..
  have u : s.check n+s.Q*s.index n=s.stack n-10*s.weight n-s.Q/2 := Int.emod_add_mul_ediv ..
  have r : s.stack n=10*s.weight n+s.Q/2+s.check n+s.Q*s.index n := by omega
  unfold step
  rw [r] at h
  grind

theorem size (n : Int) :
    s.step*s.index n≤n ∧ n<s.step*(s.index n+2) := by
  obtain ⟨ll,lh⟩ := s.remainder n
  obtain ⟨hl,hh⟩ := s.phase n
  have p := s.cp
  have q := s.mp
  have u := s.gate.middle
  have v := s.gate.high
  have lo := Int.mul_nonneg (Int.le_of_lt q)
    (show 0≤10*s.weight n+s.Q/2+s.check n by omega)
  have hi := Int.mul_le_mul_of_nonneg_left
    (show 10*s.weight n+s.Q/2+s.check n≤2*s.Q-2 by omega) (Int.le_of_lt q)
  rw [Int.mul_sub,Int.mul_left_comm s.M 2,Int.mul_comm s.M 2] at hi
  have := s.recover n
  rw [Int.mul_add,Int.mul_comm s.step 2]
  unfold step at *
  omega

theorem bounds (n : Int) :
    s.theta n*s.base≤n ∧ n<(s.theta n+2)*s.base := by
  have span : s.comparison n+s.J*s.theta n=s.index n := Int.emod_add_mul_ediv ..
  obtain ⟨lo,hi⟩ := s.comparable n
  have := s.jp
  have left := Int.mul_le_mul_of_nonneg_left
    (show s.J*s.theta n≤s.index n by omega) (Int.le_of_lt s.stepPos)
  have right := Int.mul_le_mul_of_nonneg_left
    (show s.index n+2≤s.J*(s.theta n+2) by rw [Int.mul_add,Int.mul_comm s.J 2];omega)
    (Int.le_of_lt s.stepPos)
  rw [←Int.mul_assoc,Int.mul_comm _ (s.theta n)] at left
  rw [←Int.mul_assoc,Int.mul_comm _ (s.theta n+2)] at right
  have := s.size n
  unfold base
  omega

theorem nearZero {n : Int} (nn : 0≤n) : -1≤s.theta n := by
  have b := (s.bounds n).2
  by_cases v : -1≤s.theta n
  · exact v
  have := Int.mul_nonpos_of_nonpos_of_nonneg (show s.theta n+2≤0 by omega)
    (Int.le_of_lt s.basePos)
  omega

end Scale
end GSH.Counter
