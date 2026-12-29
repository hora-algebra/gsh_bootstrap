module

public import GSH.Counter.Control

@[expose] public section

/-!
Physical ages in signed coordinates. Both sides of every role
have this form, including short arms and unshifted right arms.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


structure Face where
  u : Int
  a : Int
  l : Int
  top : Int

namespace Face
variable {f g : Face}

def pos (s : Scale) (f : Face) := f.l+s.J*f.top
def age (s : Scale) (f : Face) := 10*s.C+f.u+s.M*f.a+s.step*f.pos s

structure L (s : Scale) (f : Face) : Prop where
  bot : -11*s.C≤f.u
  neck : f.u<101*s.C
  nonneg : 0≤f.a
  small : f.a≤1010*s.C
  comp : -s.J<f.l
  below : f.l<s.J

structure R (s : Scale) (g : Face) : Prop where
  bot : -102*s.C<g.u
  neck : g.u<s.M+2*s.C
  nonneg : 0≤g.a
  small : g.a<2*s.Q
  comp : -s.J<g.l
  below : g.l<s.J

def sum (s : Scale) (f g : Face) (z : Int) := f.age s+g.age s+z*s.period
def group (s : Scale) (f g : Face) (z : Int) := f.top+g.top+z*s.Z

theorem pos_sum (s : Scale) (f g : Face) (z : Int) :
    f.pos s+g.pos s+z*s.Z*s.J=f.l+g.l+s.J*(f.group s g z) := by
  unfold pos group
  grind

theorem coords (s : Scale) (f g : Face) (z : Int) :
    f.sum s g z-20*s.C=f.u+g.u+s.M*(f.a+g.a+s.Q*(f.pos s+g.pos s+z*s.Z*s.J)) := by
  unfold sum age Scale.period Scale.base Scale.step
  grind

theorem weight (s : Scale) (f g : Face) (z : Int) :
    s.weight (f.sum s g z)=(f.u+g.u)%s.M := by
  rw [Scale.weight,coords,Int.add_mul_emod_self_left]

theorem stack (s : Scale) (f g : Face) (z : Int) :
    s.stack (f.sum s g z)=(f.u+g.u)/s.M+(f.a+g.a+s.Q*(f.pos s+g.pos s+z*s.Z*s.J)) := by
  rw [Scale.stack,coords,Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.mp)]

theorem L.right (h : f.L s) : f.R s := by
  have p := s.cp
  have m := s.gate.middle
  have q := s.gate.high
  obtain ⟨a,b,c,d,e,r⟩ := h
  exact ⟨by omega,by omega,c,by omega,e,r⟩

theorem R.age_bound (h : f.R s) :
    (f.top-2)*s.base<f.age s ∧ f.age s<(f.top+2)*s.base := by
  obtain ⟨a,b,c,d,e,r⟩ := h
  have c0 := s.cp
  have m := s.gate.middle
  have q := s.gate.high
  have u := Int.mul_nonneg (Int.le_of_lt s.mp) c
  have v := Int.mul_le_mul_of_nonneg_left (show f.a≤2*s.Q by omega) (Int.le_of_lt s.mp)
  rw [Int.mul_left_comm s.M 2] at v
  have lo := Int.mul_le_mul_of_nonneg_left (show -s.J≤f.l by omega) (Int.le_of_lt s.stepPos)
  have hi := Int.mul_le_mul_of_nonneg_left (show f.l≤s.J by omega) (Int.le_of_lt s.stepPos)
  rw [Int.mul_neg] at lo
  have big := Int.mul_le_mul_of_nonneg_left s.jp (Int.le_of_lt s.stepPos)
  have size := Int.mul_le_mul_of_nonneg_left (show 1≤s.Q by omega) (Int.le_of_lt s.mp)
  rw [Int.mul_one] at size
  rw [Int.mul_comm _ 10] at big
  rw [age,pos,Int.mul_add,←Int.mul_assoc,Int.mul_comm _ f.top,Int.sub_mul,Int.add_mul]
  change s.M≤s.step at size
  change s.M*f.a≤2*s.step at v
  unfold Scale.base
  omega

theorem L.age_bound (h : f.L s) :
    (f.top-2)*s.base<f.age s ∧ f.age s<(f.top+2)*s.base := h.right.age_bound

end Face
end GSH.Counter

