module

public import GSH.Mixed.Geom.TrialBands

@[expose] public section

/-! Full literal guards leave an interior half-band at
each high placement, including a microscopic marker window. -/
set_option autoImplicit false
namespace GSH.Mixed.Trial
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α V I : Type} {g : RawScale} {R : Raw α g}
    {w u z t : Word α} {p q h v : Nat} {a : Region}
    {i : V ⊕ I} {l r : I}

open Geom
variable {K : Control R} {P : Pins K} {J : Book α V I}
  {L H : Cut α} {B Q X : Group α} {d b c n : Nat}


def reach (g : RawScale) := g.G/2

theorem room (K : Control R) :
    4000*g.base+2*g.d≤g.period ∧ 4000*g.base*g.d+20*g.d≤reach g ∧
    reach g+g.d+4000*g.base*g.d≤g.G ∧ 1502*g.base*g.d≤reach g := by
  have := K.scales
  have := Nat.le_mul_of_pos_right g.base g.positive
  have := g.room
  unfold reach
  simp only [Nat.mul_assoc] at *
  omega

theorem WestBand.cover (yes : WestBand P w c) : CoverLeft R w (c-reach g) c := by
  have := room K
  have := yes.back
  exact ⟨Nat.sub_le ..,_,_,yes.guard,by omega,by omega⟩

theorem EastBand.cover (yes : EastBand P w c) : RightShield R w c (c+reach g) := by
  have := room K
  have := yes.ahead
  exact RightShield.of_bare yes.guard (by omega) (by omega) (by omega) (by omega)

theorem meet (west : WestBand P w c) (east : EastBand P w b)
    (order : c≤b) (pad : Iter R.pad (part w c b)) :
    HighMeeting K w (c-reach g) c b (b+reach g) :=
  ⟨P.covariant,west.left.incoming,east.right.outgoing,west.cover.1,order,pad,
    Nat.add_le_add_left (room K).2.2.2 _,east.cover.guard.2.1,west.cover.2,east.cover.guard.2.2⟩

namespace Cut
variable (L : Cut α) (z w : Word α)

theorem sequence : L.a≤L.resume z := Nat.le_add_right _ _

theorem pads (ok : Iter R.pad z) :
    Iter R.pad (part (L.join z w) L.a (L.resume z)) := by rwa [L.pad]

end Cut
end
end GSH.Mixed.Trial
