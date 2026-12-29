module

public import GSH.Counter.Install
public import GSH.Mixed.Placement

@[expose] public section

/-!
The integer counts include signed short exposures and are
converted to naturals only at an actual placement.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mixed
variable {G : RawScale} {I : Type} {r₀ : Marks I s.Z}
    {i j : I} {d p : Bool} {f g : Face} {m₀ : Mode}

namespace Fits
variable (h : Fits s G)
include h

theorem short (x : Int) (l : 98*s.base<x) (u : x<(s.Z+2)*s.base) :
    0≤x ∧ 10*G.base≤x.toNat ∧ x.toNat<(G.turns+2000)*G.base := by
  have p := s.basePos
  have n : 0≤x := by omega
  have u' := Int.mul_le_mul_of_nonneg_right
    (show s.Z+2≤s.Z+2000 by omega) (Int.le_of_lt p)
  refine ⟨n,Int.ofNat_le.mp ?_,Int.ofNat_lt.mp ?_⟩
  · rw [Int.natCast_mul,h.base,Int.toNat_of_nonneg n];omega
  · rw [Int.natCast_mul,Int.natCast_add,h.base,h.turns,Int.toNat_of_nonneg n]
    exact Int.lt_of_lt_of_le u u'

theorem split (a : f.U s r₀ i d) (b : g.V s r₀ j p)
    (l : 0≤z) (q : Nat) (e : f.sum s g z=q) :
    Raw.Split G q (f.age s).toNat (g.age s).toNat z.toNat := by
  obtain ⟨f₀,f₁,f₂⟩ := h.short _ a.span.1 a.span.2
  obtain ⟨g₀,g₁,g₂⟩ := h.short _ b.span.1 b.span.2
  refine ⟨Int.ofNat_inj.mp ?_,f₁,g₁,f₂,g₂⟩
  rw [Int.natCast_add,Int.natCast_mul,Int.natCast_add,h.period,
    Int.toNat_of_nonneg f₀,Int.toNat_of_nonneg g₀,Int.toNat_of_nonneg l]
  exact e.symm

theorem high (a : f.HighL s m₀) (b : g.HighR s p m₀) :
    8*s.C.toNat≤(f.age s).toNat ∧ (f.age s).toNat<2*G.base ∧
    8*s.C.toNat≤(g.age s).toNat ∧ (g.age s).toNat<1502*G.base := by
  obtain ⟨x,y⟩ := a.span
  obtain ⟨k,l⟩ := b.span
  have := h.base
  have := s.cp
  omega

theorem natural (x y z q : Nat) (e : q=x+y+z*G.period) :
    (q:Int)=(x:Int)+y+(z:Int)*s.period := by
  rw [e,Int.natCast_add,Int.natCast_mul,Int.natCast_add,h.period]

end Fits
end GSH.Counter

