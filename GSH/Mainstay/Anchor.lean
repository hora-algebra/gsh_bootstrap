module

public import GSH.Mainstay.Short

@[expose] public section

/-!
The anchor is the sole aligned meeting with a long successor.
Trim relative to the output rather than absolute position is
preserved on the common suffix.
-/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom Avoider
variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}

namespace AlignedTail
variable (h : AlignedTail K u v a b F G)
include h

theorem relative (x : i≤F.count R) (y : j≤G.count R)
    (e : F.count R-i=G.count R-j) : F.pos R i+b=G.pos R j+a := by
  have p := F.pos_diff R x
  have q := G.pos_diff R y
  have := h.stop
  rw [h.pair.period,e] at p
  change F.stop R=_ at p
  change G.stop R=_ at q
  omega

theorem long (hit : F.Long u K i) (y : j≤G.count R)
    (e : F.count R-i=G.count R-j) : G.Long v K j := by
  obtain ⟨H,r,span,x,k,bound,eq⟩ := hit
  obtain ⟨X,pair,seen⟩ := h.sees r
  have count := pair.count h.slide.cov r.2.1
  have := h.relative x y e
  have := pair.pos h.slide.cov r.2.1 k
  exact ⟨X,seen,by omega,y,k,by omega,by omega⟩

theorem anchor_le : F.count R-F.anchor u K ≤ G.count R-G.anchor v K := by
  rcases F.anchor_cases u K with e|hit
  · omega
  have := K.wide
  have := g.positive
  have := h.west.anchor_bounds K (by omega)
  have := h.east.anchor_bounds K (by omega)
  have := h.short
  let j := G.count R-(F.count R-F.anchor u K)
  have low : j≤G.count R := Nat.sub_le ..
  have eq : F.count R-F.anchor u K=G.count R-j := by unfold j;omega
  rw [Run.Long.anchor_eq h.east (by omega) (h.long hit low eq),eq]
  exact Nat.le_refl _

theorem anchor : F.count R-F.anchor u K=G.count R-G.anchor v K :=
  Nat.le_antisymm h.anchor_le h.symm.anchor_le

end AlignedTail
end GSH.Fixture

