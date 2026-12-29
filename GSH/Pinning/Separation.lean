module

public import GSH.Pinning.Receipt

@[expose] public section

/-!
The physical arms are arithmetic relations. A live left additionally
requires existence of one opposite arithmetic tag, independent of
all letters and horizon choices. Every intended offer and every
successful arithmetic agreement passes this test.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    (B : Assembly P A k) {t v : B.F.Tag} {x x' y y' z w j : Int}

def west (t : B.F.Tag) (x : Int) := B.F.L t x ∧ ∃ y, B.F.R t y

theorem westCoarse (l : B.F.L t x) (g : B.west v x')
    (lo : -1≤j) (hi : j≤1) (wp : 2≤w) (tol : w+5≤P.δ)
    (near : Close B.F.N w (x+P.D*j) x') : t.1=v.1 := by
  obtain ⟨a,rfl,rfl,aa⟩ := l
  obtain ⟨⟨b,rfl,rfl,bb⟩,_,d,e,_,dd,_⟩ := g
  rw [B.total] at near
  exact Coupling.sameLeft aa.1.1 bb.1.1 dd.1 (same.mp e.symm).1 lo hi wp tol near

theorem eastCoarse (l : B.F.R t y) (g : B.F.R v y')
    (lo : -1≤j) (hi : j≤1) (wp : 2≤w) (tol : w+5≤P.δ)
    (near : Close B.F.N w (y+P.D*j) y') : t.1=v.1 := by
  obtain ⟨a,rfl,rfl,aa,_⟩ := l
  obtain ⟨b,rfl,rfl,bb,_⟩ := g
  rw [B.total] at near
  exact Coupling.sameRight aa.1 bb.1 lo hi wp tol near

theorem westFine (l : B.F.L t x) (g : B.west v x')
    (lo : -1≤j) (hi : j≤1)
    (near : Close B.F.N 105 (x+P.D*j) x') : t=v := by
  obtain ⟨a,rfl,rfl,aa⟩ := l
  obtain ⟨⟨b,rfl,rfl,bb⟩,_,d,e,_,dd,_⟩ := g
  rw [B.total] at near
  exact same.mpr (Coupling.sameLeftFine aa.1.1 bb.1.1 dd.1 (same.mp e.symm).1 lo hi near)

theorem eastFine (l : B.F.R t y) (g : B.F.R v y')
    (lo : -1≤j) (hi : j≤1)
    (near : Close B.F.N 105 (y+P.D*j) y') : t=v := by
  obtain ⟨a,rfl,rfl,aa,_⟩ := l
  obtain ⟨b,rfl,rfl,bb,_⟩ := g
  rw [B.total] at near
  exact same.mpr (Coupling.sameRightFine aa.1 bb.1 lo hi near)

theorem westUnique (l : B.F.L t x) (g : B.west v x) : t=v := by
  apply B.westFine (j:=0) l g (by decide) (by decide)
  rw [Int.mul_zero,Int.add_zero]
  exact Close.refl (by decide)

theorem eastUnique (l : B.F.R t y) (g : B.F.R v y) : t=v := by
  apply B.eastFine (j:=0) l g (by decide) (by decide)
  rw [Int.mul_zero,Int.add_zero]
  exact Close.refl (by decide)

theorem leftShort (l : B.F.L t x) : 0<x ∧ 1000*x<B.F.N := by
  obtain ⟨a,rfl,rfl,aa⟩ := l
  rw [B.total]
  exact Wiring.short aa.1.1

theorem extraLong (l : B.F.L t x) (out : ∀ j, (B.F.info t).1≠.ordinary j) :
    10000*((B.F.lev n).M+B.F.a)<x := by
  obtain ⟨a,rfl,rfl,aa⟩ := l
  exact Wiring.long aa.1.1 out

theorem westFar (l : B.F.L t x) (g : B.west v x')
    (wp : 2≤w) (tol : w+5≤P.δ) (diff : t.1≠v.1) :
    x+w<x' ∨ x'+w<x := by
  by_cases left : x+w<x'
  · exact .inl left
  by_cases right : x'+w<x
  · exact .inr right
  apply False.elim
  apply diff
  apply B.westCoarse (j:=0) l g (by decide) (by decide) wp tol
  rw [Int.mul_zero,Int.add_zero]
  exact ⟨x'-x,by omega,by omega,by rw [show x+(x'-x)=x' by omega]⟩

end GSH.Pinning.Assembly

