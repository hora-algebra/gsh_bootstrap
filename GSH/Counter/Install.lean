module

public import GSH.Counter.Mask

@[expose] public section

/-!
The core receives the same integer on an exposed count and
at the mathematical origin. On unequal tags the only error
is the carry from one W-digit. On an agreement, signing the
two core arms changes neither the neutral digit nor the
underlying period of the exposure.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mix Mix.Residues
variable {I : Type} {B Y X W : Int}

namespace Core
variable (c : Core s) {f g : Face} {p e : Bool} {i j : Int}

theorem aligned (p : Bool) (ξ : Int) (pair : a+b=c.limb n)
    (top : i+j=neut s n) :
    lower s p ξ a i+upper s p (n%s.W-ξ) b j=s.weight n := by
  have h := c.recombine n
  rw [←pair,←top] at h
  unfold lower upper
  have eq := Seed.sum p n ξ s.W
  rw [Int.mul_add,Int.mul_add] at h
  omega

theorem comp (n k : Int) : c.limb (n+s.C*k)=c.limb n := by
  rw [limb,←c.identity,Int.mul_assoc,Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.wp),
    Int.add_mul_emod_self_left];rfl

theorem period (n : Int) : c.limb (n%s.period)=c.limb n := by
  obtain ⟨q,v⟩ := s.residue
  have h := Int.emod_add_mul_ediv n s.period
  rw [v,Int.mul_assoc] at h
  rw [v]
  exact (c.comp (n%(s.C*q)) (q*(n/(s.C*q)))).symm.trans (congrArg c.limb h)

theorem read (f g : Face) (z : Int) (left : f.u=lower s p ξ a i)
    (right : g.u=upper s e η b j) :
    c.limb (f.sum s g z)=
    (a+b+(liftL p s.W ξ+liftR e s.W η)/s.W)%c.order := by
  let r := f.a+g.a+s.Q*(f.pos s+g.pos s+z*s.Z*s.J)
  have h := Face.coords s f g z
  rw [left,right,lower,upper] at h
  have d : f.sum s g z=
      (liftL p s.W ξ+liftR e s.W η+s.W*(a+b))+s.C*(20+i+j+1000*r) := by
    unfold r
    rw [s.gate.middle] at h
    grind
  rw [d,c.comp,limb,Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.wp)]
  congr 1
  omega

theorem tolerance (h : Seed p s.W n ξ) (k : Seed e s.W m η) :
    -2≤(liftL p s.W ξ+liftR e s.W (m%s.W-η))/s.W ∧
    (liftL p s.W ξ+liftR e s.W (m%s.W-η))/s.W≤2 := by
  obtain ⟨l,r,_⟩ := h.bounds
  obtain ⟨_,_,v,u⟩ := k.bounds
  constructor
  · rw [Int.le_ediv_iff_mul_le s.wp]; omega
  · rw [Int.ediv_le_iff_le_mul s.wp]; omega

theorem Lbottom (f : Face) (left : f.u=lower s p ξ a i) :
    f.age s%s.W=ξ%s.W := by
  have eq := (lift_mod p s.W ξ 0).1
  have c := Int.emod_eq_zero_of_dvd s.core
  have m := Int.emod_eq_zero_of_dvd (Int.dvd_trans s.core s.bottom)
  have t := Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_trans s.core s.bottom) s.center)
  simp only [Face.age,left,lower,Int.add_emod,Int.mul_emod,c,m,t,eq,Int.emod_self,
    Int.zero_mul,Int.mul_zero,Int.zero_emod,Int.zero_add,Int.add_zero,Int.emod_emod]

theorem Rbottom (g : Face) (right : g.u=upper s p η b j) :
    g.age s%s.W=η%s.W := by
  have eq := (lift_mod p s.W 0 η).2
  have c := Int.emod_eq_zero_of_dvd s.core
  have m := Int.emod_eq_zero_of_dvd (Int.dvd_trans s.core s.bottom)
  have t := Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_trans s.core s.bottom) s.center)
  simp only [Face.age,right,upper,Int.add_emod,Int.mul_emod,c,m,t,eq,Int.emod_self,
    Int.zero_mul,Int.mul_zero,Int.zero_emod,Int.zero_add,Int.add_zero,Int.emod_emod]

end Core
end GSH.Counter

