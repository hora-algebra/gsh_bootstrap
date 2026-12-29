module

public import GSH.GuardScale.Distinct

@[expose] public section

/-!
Strip off the two lower physical fields around the policy.
The contribution of either side need not itself be unsigned.
On agreement the low components add without a carry.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook
variable {F Q x y z a b n d t v m k α β : Int}


theorem congr {N : Int} (e : x%N=y%N) :
    ∃ k, x=y+N*k := by
  obtain ⟨k,t⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  exact ⟨k,by omega⟩

theorem Reads.relocate (h : Reads F Q x a) (e : y%(F*Q*3)=x%(F*Q*3)) :
    Reads F Q y a := by
  obtain ⟨c,l,m,f⟩ := h
  obtain ⟨k,rfl⟩ := congr e
  exact ⟨c,l+3*k,m,by grind⟩

theorem west (h : Digit F v) (e : x=F*Q+(v+F*a)) :
    Reads F Q x a := ⟨v,1,lower h,by grind⟩

theorem east (h : Digit F t) (g : Digit F (t+v))
    (e : x=v+F*a+F*Q*k) : Reads F Q x a :=
  ⟨v,k,by unfold Digit Signed at *;omega,by grind⟩

theorem cons (p : 0<F) (d : 0<t) (h : Digit F v) (g : Digit t α)
    (u : x=v+F*(a+Q*k)) :
    ((α+t*x)/(t*F))%Q=a%Q := by
  have z : Digit (t*F) (α+t*v) := Ordinary.combine d g h
  have e : α+t*x=α+t*v+t*F*(a+Q*k) := by grind
  rw [e,Int.add_mul_ediv_left _ _ (Int.ne_of_gt (Int.mul_pos d p)),
      Int.ediv_eq_zero_of_lt z.1 z.2,Int.zero_add,Int.add_mul_emod_self_left]

theorem equals {x' y' v' : Int}
    (p : 0<F) (d : 0<t) (e : (x+y)%(F*Q*3)=x'+y')
    (l : x'=F*Q+(v+F*a)) (r : y'=v'+F*b+F*Q*k)
    (g : Digit F (v+v')) (w : Digit t (α+β)) :
    ((α+t*x+(β+t*y))/(t*F))%Q=(a+b)%Q := by
  obtain ⟨j,q⟩ := congr (N:=F*Q*3) (x:=x+y) (y:=x'+y')
    (by rw [←e,Int.emod_emod])
  rw [show α+t*x+(β+t*y)=α+β+t*(x+y) by grind]
  exact cons p d g w (k:=1+k+3*j) (by grind)

theorem lower_same {x' y' : Int} (h : x=F*Q+(α+F*x')) (g : y=F*Q+(α+F*y'))
    (same : x=y) (p : 0<F) : x'=y' := by
  have eq : F*x'=F*y' := by omega
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p) eq

end
end GSH.GuardScale

