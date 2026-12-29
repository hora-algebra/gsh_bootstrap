module

public import GSH.Counter.Obtain

@[expose] public section

/-!
Far top coefficients. A single assignment to the finite tag
alphabet, made after the concrete tags have been formed, works
simultaneously for all counts and agreement metadata.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mix Mix.Carry
variable {I : Type} {Z : Int}

structure Marks (I : Type) (Z : Int) where
  mu : I → Int
  lower : ∀ i, 42*Z<100*mu i
  upper : ∀ i, 100*mu i<43*Z
  apart : ∀ i j k l, i≠j → -500≤mu i-mu j-(mu k-mu l) →
    mu i-mu j-(mu k-mu l)≤500 → i=k

theorem marks (h : Listed I) :
    ∃ Z, 10000000≤Z ∧ Nonempty (Marks I Z) := by
  obtain ⟨b,space,p,_⟩ := Pilot.addresses h (U:=1) (by decide) (g:=500) (by decide)
  let f (i : I) := (b.addr i)%b.order
  let top := 100*(b.order+1000000)
  let a (i : I) := 42*(b.order+1000000)+f i+1
  refine ⟨top,by unfold top; omega,⟨a,?_,?_,?_⟩⟩
  · intro i; have := Int.emod_nonneg (b.addr i) (Int.ne_of_gt p)
    unfold top a f;omega
  · intro i; have := Int.emod_lt_of_pos (b.addr i) p
    unfold top a f;omega
  · intro i j k l neq h₁ h₂
    have close : Carry.Close b.order (f i-f j) (f k-f l) 500 := by
      unfold a at h₁ h₂
      exact Close.near (by omega) (by omega)
    have d (i j : I) : Carry.Close b.order (b.addr i-b.addr j) (f i-f j) 0 :=
      (Close.rep ..).sub (Close.rep ..)
    have u := (d i j).trans (close.trans (d k l).symm)
    have v := b.hit (x:=i) (i:=none) (j:=some j) (y:=k) (k:=none) (l:=some l)
      (by simpa only [Addresses.Book.atOpt,Addresses.value,Int.add_zero,Int.zero_add,space] using u)
    simpa [neq] using v

namespace Marks
variable (m₀ : Marks I Z)

def veto (i : I) (ν : Int) := ∃ j, j≠i ∧ Z-20≤ν+m₀.mu j ∧ ν+m₀.mu j≤Z+220

theorem cost (t : Int) : Mix.Small (fun i => m₀.veto i (t-m₀.mu i)) 1 := by
  apply Mix.Small.unique
  rintro i j ⟨k,ki,a,b⟩ ⟨l,_,c,d⟩
  exact m₀.apart i k j l (Ne.symm ki) (by omega) (by omega)

end Marks
end GSH.Counter

