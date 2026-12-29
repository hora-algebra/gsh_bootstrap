module

public import GSH.Ages.Window

@[expose] public section

/-!
A quotient presentation of the information needed on the
right at a genuine low agreement. Equality of the quotient
implies all intrinsic digit tests, at arbitrary finite sets
of allowed offsets, as well as all short residual assertions.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


namespace Core
variable {c : Core s} {P : Int}

structure Views (c : Core s) (P n m : Int) : Prop where
  bot : n%s.W=m%s.W
  neutral : neut s n=neut s m
  empty : c.floorEdge n ↔ c.floorEdge m
  full : c.roofEdge n ↔ c.roofEdge m
  chk : s.check n=s.check m
  tests : s.comparison n%P=s.comparison m%P
  high : s.comparison n=s.J-1 ↔ s.comparison m=s.J-1
  stage : classifyTop s (s.stage n)=classifyTop s (s.stage m)

namespace Views
variable (e : Views c P n m)
include e

theorem carried (t : Int) : c.carry n t=c.carry m t := by
  have a := e.empty
  have b := e.full
  unfold floorEdge at a
  unfold roofEdge at b
  have f : decide (c.limb n=0)=decide (c.limb m=0) := by simp [a]
  have g : decide (c.limb n=c.order-1)=decide (c.limb m=c.order-1) := by simp [b]
  rw [carry,carry,e.neutral,e.bot,f,g]

theorem offset (div : P∣s.J) (l : -s.W<t) (h : t<s.W) :
    (s.index (n+t)+1)%P=(s.index (m+t)+1)%P := by
  have same := e.tests
  unfold Scale.comparison at same
  rw [Int.emod_emod_of_dvd _ div,Int.emod_emod_of_dvd _ div] at same
  rw [c.offset n l h,c.offset m l h,e.chk,e.carried t]
  exact Mix.Residues.congr_add (Mix.Residues.congr_add same rfl) rfl

theorem tiny (l : 0≤r) (h : r<s.W) :
    (n%s.period=r ↔ m%s.period=r) := by
  have ⟨_,top,_⟩ := bounded_top s _ _ e.stage
  rw [c.residual n l h,c.residual m l h,e.neutral,e.empty,e.bot,e.chk,e.high,top]

theorem detects (T y : Int) (div : T∣s.W) :
    s.detects T n y ↔ s.detects T m y := by
  have e₀ := Mix.Residues.down e.bot div
  unfold Scale.detects
  rw [e.chk,e₀]
  have t₁ := single_band (s:=s) n
  have t₂ := single_band (s:=s) m
  rw [e.neutral] at t₁
  have a := t₁.trans t₂.symm
  exact and_assoc.symm.trans ((and_congr a Iff.rfl).trans and_assoc)

theorem openAt : Table.openAt (s:=s) n ↔ Table.openAt (s:=s) m := by
  obtain ⟨h,_,l,_⟩ := bounded_top s _ _ e.stage
  exact and_congr l h

end Views
end Core
end GSH.Counter

