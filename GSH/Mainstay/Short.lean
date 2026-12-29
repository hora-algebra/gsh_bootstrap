module

public import GSH.Mainstay.Tail

@[expose] public section

/-!
The default right trim depends only on the common suffix.
Differences in exponent may be arbitrarily large.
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


theorem target : F.target R u+b=G.target R v+a := by
  cases e : F.preview R u with
  | some H =>
    have d := Run.preview_some.mp e
    obtain ⟨X,pair,t⟩ := h.sees d
    rw [d.target_eq,t.target_eq,pair.starts h.slide.cov d.2.1]
  | none =>
    cases f : G.preview R v with
    | some H =>
      obtain ⟨_,_,hit⟩ := h.symm.sees (Run.preview_some.mp f)
      rw [Run.preview_some.mpr hit] at e
      contradiction
    | none => simpa [Run.target,e,f] using h.stop

theorem short_le :
    F.count R-F.short R u ≤ G.count R-G.short R v := by
  have d := h.target
  have e := h.stop
  have := K.wide
  have z := h.west.short_bounds (by omega)
  have t := h.east.short_bounds (by omega)
  have i := F.pos_diff R (h.west.short_end (by omega)).1
  have j := G.pos_diff R (h.east.short_end (by omega)).1
  change F.stop R=_ at i
  change G.stop R=_ at j
  rw [h.pair.period] at i z
  apply Nat.le_of_not_gt
  intro lt
  have l := Nat.mul_le_mul_right G.q (show G.count R-G.short R v+1≤F.count R-F.short R u from lt)
  rw [Nat.add_mul,Nat.one_mul] at l
  omega

theorem short : F.count R-F.short R u=G.count R-G.short R v :=
  Nat.le_antisymm h.short_le h.symm.short_le

end AlignedTail
end GSH.Fixture

