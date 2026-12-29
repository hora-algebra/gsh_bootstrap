module

public import GSH.Mixed.Geom.Firm
public import GSH.Mixed.Geom.ReviewLow
public import GSH.Remains.Assembly

@[expose] public section

/-!
Two physical low right readings have the same suffix at
the cut. The beginning of the power need not be visible.
-/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom Avoider
variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}

structure AlignedTail (K : Control R) (u v : Word A) (a b : Nat) (F G : Run A) : Prop where
  slide : Slide R u v a b
  pair : Rim a b F G
  west : F.Yes R u (2*K.pre)
  east : G.Yes R v (2*K.pre)
  lo : F.lo≤a
  next : G.lo≤b
  past : a+4*g.d≤F.stop R
  later : b+4*g.d≤G.stop R


namespace AlignedTail
variable (h : AlignedTail K u v a b F G)
include h

theorem symm : AlignedTail K v u b a G F :=
  ⟨h.slide.symm,h.pair.symm,h.east,h.west,h.next,h.lo,h.later,h.past⟩

theorem stop : F.stop R+b=G.stop R+a := by
  have := K.wide;have := g.positive
  have := h.west.inner (by omega)
  have := h.east.inner (by omega)
  have := h.west.span
  have := h.east.span
  exact h.pair.stop h.slide.cov h.west (by omega) h.east (by omega)

theorem phase : F.phase R=G.phase R := h.pair.letters h.slide.cov h.west

theorem sees (hit : F.Sees R u H) : ∃ X, Twin a b H X ∧ G.Sees R v X := by
  have := h.past
  have := hit.2.2
  have := hit.2.1.offset
  have := hit.2.1.small
  have := g.positive
  obtain ⟨X,pair,yes,_⟩ := h.slide.moves hit.2.1 (by omega)
  have := pair.left
  have := pair.starts h.slide.cov hit.2.1
  have := h.stop
  have := h.next
  exact ⟨X,pair,fun e => by subst X;omega,yes,by omega,by omega⟩

end AlignedTail
end GSH.Fixture

