module

public import GSH.Counter.Colors

@[expose] public section

/-!
A chosen long bottom digit contracts to the prescribed
high phase and record and exposes the required non-short
right residue. The shift maps plain positions strictly into
the previous W-cell; it leaves every congruence intact.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mix Mix.Residues
variable {I : Type} {B Y X W : Int}

def liftL (p : Bool) (W ξ : Int) := if p then ξ-W else ξ
def liftR (p : Bool) (W η : Int) := if p then η+W else η

theorem lift_sum (p : Bool) (W ξ η : Int) : liftL p W ξ+liftR p W η=ξ+η := by
  cases p <;> simp [liftL,liftR] <;> omega

theorem lift_mod (p : Bool) (W ξ η : Int) :
    liftL p W ξ%W=ξ%W ∧ liftR p W η%W=η%W := by
  cases p <;> simp [liftL,liftR,Int.sub_emod_right,Int.add_emod_right]

namespace Bottom
variable (r₀ : Bottom I B Y X)

theorem high (p : 0<W) (w : r₀.size∣W) (n z : Int) (i : I) :
    ∃ ξ a, Digit W ξ ∧ X<ξ ∧ ξ<W-X ∧ ξ%B=z%B ∧ r₀.long i ξ ∧
      Gates.Center r₀.T a ∧ Carry.Close r₀.T ξ a (r₀.T/1000) ∧
      Y<(n%W-ξ)%r₀.T := by
  obtain ⟨a,e,q⟩ := r₀.color (n%W)
  have sz : 1000*B≤r₀.T := by
    have := r₀.large;have := r₀.xn;have := r₀.yn;omega
  obtain ⟨x,g,l,h,c⟩ := Gates.every_class r₀.bp sz e z
  obtain ⟨ξ,d,m,t⟩ := r₀.crt p w x (r₀.name i)
  have t₀ := r₀.tp
  have r : ξ%r₀.T=x := by rw [m,Int.emod_eq_of_lt (by omega) (by omega)]
  obtain ⟨b,f⟩ := r₀.ample w d (by omega) (by omega)
  have near := (Carry.Close.of_eq_mod m).trans c
  rw [Int.zero_add] at near
  have := r₀.valid i
  have := r₀.xn
  exact ⟨ξ,a,d,b,f,(down m r₀.div).trans g,
    t.trans (Int.emod_eq_of_lt (by omega) (by omega)),e,near,q ξ near⟩

theorem plain_lift (p : Bool) (u : -X≤x) (v : x≤X)
    (l : X<ξ) (h : ξ<W-X) :
    if p then -W<liftL p W ξ-x ∧ liftL p W ξ-x<0
    else 0<liftL p W ξ-x ∧ liftL p W ξ-x<W := by
  cases p <;> simp [liftL] <;> omega

end Bottom

structure Seed (p : Bool) (W n ξ : Int) : Prop where
  digit : Digit W ξ
  away : p=true → 0<ξ

namespace Seed
variable {p : Bool}
theorem bounds (h : Seed p W n ξ) :
    -W<liftL p W ξ ∧ liftL p W ξ<W ∧
    -W<liftR p W (n%W-ξ) ∧ liftR p W (n%W-ξ)<2*W := by
  obtain ⟨⟨a,b⟩,e⟩ := h
  obtain ⟨l,r⟩ := Ordinary.rem (show 0<W by omega) n
  cases p <;> simp [liftL,liftR] at * <;> omega

theorem sum (p : Bool) (n ξ W : Int) :
    liftL p W ξ+liftR p W (n%W-ξ)=n%W := by
  rw [lift_sum];omega

end Seed
end GSH.Counter

