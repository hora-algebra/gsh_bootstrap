module

public import GSH.Addresses.Loss
public import GSH.Pinning.Config
public import GSH.LowPulse.Block

@[expose] public section

/-!
One uniform large radix for the complete block. Every active
slot except a foreign address is an ordinary signed complement
of a fixed unsigned left or right digit.
-/
set_option autoImplicit false
namespace GSH.GuardBook
noncomputable section
open Classical
variable {A P I : Type} {x y z w u v h : Int}


structure Scale where
  r : Int
  width : 1000≤r

namespace Scale
variable (s : Scale)
def r₂ := 10*s.r
def step := 200*s.r₂
def b := 14*s.step
def gap := 20*s.r₂
def level (j : Fin 20) := (j.val+1:Int)*s.gap
theorem rp : 0<s.r₂ := by unfold r₂;have := s.width;omega
theorem hp : 0<s.step := by unfold step;have := s.rp;omega
theorem room : 2*s.r₂<s.step := by unfold step;have := s.rp;omega
theorem bp : 0<s.b := by unfold b;have := s.hp;omega
theorem gp : 0<s.gap := by unfold gap;have := s.rp;omega
theorem zero : Digit s.b 0 := ⟨Int.le_refl _,s.bp⟩
theorem tag : Digit s.b s.gap := by
  unfold Digit b step gap
  have := s.rp
  omega

theorem levelbound (j : Fin 20) :
    s.gap≤s.level j ∧ s.level j≤20*s.gap := by
  constructor
  · exact (Int.one_mul s.gap).symm ▸
      Int.mul_le_mul_of_nonneg_right (show (1:Int)≤j.val+1 by omega) (Int.le_of_lt s.gp)
  · exact Int.mul_le_mul_of_nonneg_right (show (j.val:Int)+1≤20 by omega) (Int.le_of_lt s.gp)

theorem level_ok (j : Fin 20) : Digit s.b (s.level j) := by
  have a := s.levelbound j
  have b := s.gp
  unfold Digit Scale.b step
  unfold gap at a b
  omega

theorem location (i : I) (f : Addresses.Place I) :
    Digit s.b (Addresses.loc s.step i f) := Addresses.amount s.hp i f

end Scale
variable {s : Scale}

inductive Shape (s : Scale)
  | left (t : Int) (d : Digit s.b t)
  | right (t : Int) (d : Digit s.b t)
  | foreign

namespace Shape
variable {a : Shape s}

def L (a : Shape s) (x : Int) : Prop :=
  match a with
  | .left t _ => x=t
  | .right t _ => Digit s.b (x+t)
  | .foreign => Addresses.U s.step x

def R (a : Shape s) (x : Int) : Prop :=
  match a with
  | .left t _ => Digit s.b (t+x)
  | .right t _ => x=t
  | .foreign => Addresses.V s.step x

theorem left_bound (l : a.L x) : Signed s.b x := by
  cases a with
  | left t d => change x=t at l; rw [l]; exact Stages.basic_signed d
  | right t d =>
    change Digit s.b (x+t) at l
    unfold Digit at *
    unfold Signed
    omega
  | foreign => exact Stages.basic_signed (Addresses.valid s.hp l)

theorem right_bound (r : a.R x) : Signed s.b x := by
  cases a with
  | right t d => change x=t at r; rw [r]; exact Stages.basic_signed d
  | left t d =>
    change Digit s.b (t+x) at r
    unfold Digit at *
    unfold Signed
    omega
  | foreign =>
    have d := Addresses.safe s.hp (a:=0) (.inl rfl) r
    rw [Int.zero_add] at d
    exact Stages.basic_signed d

theorem compatible (l : a.L x) (r : a.R y) : Digit s.b (x+y) := by
  cases a with
  | left t d => change x=t at l;rw [l];exact r
  | right t d => change y=t at r;rw [r];exact l
  | foreign => exact Addresses.safe s.hp l r

theorem full (a : Shape s) (d : Digit s.b z) : ∃ x y, a.L x ∧ a.R y ∧ x+y=z := by
  cases a with
  | left t e =>
    refine ⟨t,z-t,rfl,?_,by omega⟩
    change Digit s.b (t+(z-t))
    rwa [show t+(z-t)=z by omega]
  | right t e =>
    refine ⟨z-t,t,?_,rfl,by omega⟩
    change Digit s.b (z-t+t)
    rwa [Int.sub_add_cancel]
  | foreign => exact Addresses.split s.hp d.1 d.2

end Shape
end
end GSH.GuardBook

