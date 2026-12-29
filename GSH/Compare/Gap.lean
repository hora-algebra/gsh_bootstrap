module

public import GSH.Compare.Values

@[expose] public section

/-! All separations are cyclic, with a common surplus of 1000. -/
set_option autoImplicit false
namespace GSH.Compare
variable {x y z u v w r s t b m : Int}

theorem separate_one (a : I x) (c : J y) : ¬Close B 1000 (one+x) y := by
  rintro ⟨e,l,h,f⟩
  unfold I at a;unfold J at c;unfold B one at f;omega

theorem separate_two (a : I x) (c : I y) (d : J z) : ¬Close B 1000 (x+y) (two+z) := by
  rintro ⟨e,l,h,f⟩
  unfold I at a c;unfold J at d;unfold B two at f;omega

theorem far_ne_zero : ¬Close B 1000 far 0 := by
  rintro ⟨e,l,h,f⟩
  unfold B far at f;omega

theorem disjoint (a : shifted.L x) (c : shifted.R y) : ¬Close B 1000 x y := by
  change I (x-mid) at a
  change J (y+mid) at c
  rintro ⟨e,l,h,f⟩
  unfold I mid at a;unfold J mid at c;unfold B at f;omega

theorem common (a : Close m r x z) (c : Close m s y z) (e : r+s≤1000) :
    Close m 1000 x y := Multiple.loosen e (a.trans c.symm)

theorem incompatible (a : Close B r far z) (c : Close B s 0 z) (e : r+s≤1000) : False :=
  far_ne_zero (common a c e)

theorem incompatible_one (a : I x) (c : J y)
    (u : Close B r (one+x) z) (v : Close B s y z) (e : r+s≤1000) : False :=
  separate_one a c (common u v e)

theorem incompatible_two (a : I x) (c : I y) (d : J z)
    (u : Close B r (x+y) w) (v : Close B s (two+z) w) (e : r+s≤1000) : False :=
  separate_two a c d (common u v e)

theorem incompatible_signed (a : shifted.L x) (c : shifted.R y)
    (u : Close B r x z) (v : Close B s y z) (e : r+s≤1000) : False :=
  disjoint a c (common u v e)

end GSH.Compare

