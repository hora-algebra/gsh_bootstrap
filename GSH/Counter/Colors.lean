module

public import GSH.Counter.Bottom

@[expose] public section

/-!
The residue and color can be chosen before any concrete
low code. They leave a full margin at both ends of the W
digit. Thus the signed shift by −W does not approach zero.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mix Mix.Residues
variable {I : Type} {B Y X W : Int}

namespace Bottom
variable (r₀ : Bottom I B Y X)

theorem crt (p : 0<W) (w : r₀.size∣W) (x y : Int) :
    ∃ a, Digit W a ∧ a%r₀.T=x%r₀.T ∧ a%r₀.codeMod=y%r₀.codeMod := by
  obtain ⟨a,b,c⟩ := r₀.cop.crt x y
  exact ⟨a%W,Ordinary.rem p _,(Int.emod_emod_of_dvd _ (Int.dvd_trans r₀.tdiv w)).trans b,
    (Int.emod_emod_of_dvd _ (Int.dvd_trans r₀.cdiv w)).trans c⟩

theorem low (p : 0<W) (w : r₀.size∣W) (n : Int) :
    ∃ a, Digit W a ∧ a%r₀.T=0 ∧
      (n%W-a)%r₀.codeMod=0 ∧ (n%W-a)%r₀.T=n%r₀.T := by
  obtain ⟨a,b,t,c⟩ := r₀.crt p w 0 n
  rw [Int.zero_emod] at t
  refine ⟨a,b,t,?_,?_⟩
  · rw [Int.sub_emod,Int.emod_emod_of_dvd _ (Int.dvd_trans r₀.cdiv w),c,
       Int.sub_self,Int.zero_emod]
  · rw [Int.sub_emod,Int.emod_emod_of_dvd _ (Int.dvd_trans r₀.tdiv w),t,
       Int.sub_zero,Int.emod_emod]

theorem color (n : Int) :
    ∃ a, Gates.Center r₀.T a ∧
      ∀ x, Carry.Close r₀.T x a (r₀.T/1000) → Y<(n-x)%r₀.T := by
  have sz : 1000*Y≤r₀.T := by
    have := r₀.bp;have := r₀.xn;have := r₀.large;omega
  have e : 2*(r₀.T/2)=r₀.T := by have := r₀.center;omega
  rcases Gates.universal_color (n:=n) r₀.tp sz r₀.center e with h|h
  · exact ⟨_,Or.inl r₀.center,h⟩
  · exact ⟨_,Or.inr e,h⟩

theorem ample (w : r₀.size∣W) (p : Digit W x) (l : r₀.T≤5*(x%r₀.T))
    (h : 5*(x%r₀.T)≤4*r₀.T) :
    X<x ∧ x<W-X := by
  have := r₀.bp
  have := r₀.xn
  have := r₀.yn
  have := r₀.large
  obtain ⟨a,b⟩ := p
  constructor
  · by_cases k : x<r₀.T
    · rw [Int.emod_eq_of_lt a k] at l;omega
    · omega
  · by_cases k : x<W-r₀.T
    · omega
    · have eq : x-W+r₀.T=x%r₀.T := by
        rw [←Int.emod_eq_of_lt (a:=x-W+r₀.T) (b:=r₀.T) (by omega) (by omega),
            Int.add_emod_right,Int.sub_emod,
            Int.emod_eq_zero_of_dvd (Int.dvd_trans r₀.tdiv w),Int.sub_zero,Int.emod_emod]
      omega

end Bottom
end GSH.Counter

