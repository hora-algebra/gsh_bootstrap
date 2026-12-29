module

public import GSH.Mixed.Geom.TrialBare

@[expose] public section

/-! A high placement gives the literal band guards with
the exact demanded endpoint in the route induction. -/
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


def high (offer : (R.layout w).Offers (.high p)) (pos : Raw.High g p q c) : Cut α :=
  have fits : p+8*g.G≤c ∧ c=c ∧ c≤p+12*g.G := pos.fits
  have := g.gap
  have endAt := offer.1
  ⟨w,c,c,p+20*g.G,.high,Nat.le_refl _,by omega,by omega,endAt⟩

theorem high_place (offer : (R.layout w).Offers (.high p)) (pos : Raw.High g p q c) :
    (high offer pos).place R (.high p) := ⟨.high pos,rfl,Nat.le_refl _⟩

theorem high_band (offer : (R.layout w).Offers (.high p)) (pos : Raw.High g p q c)
    (left : LitLeft P w c) (right : RightTest P w c) (off : SignedRight K w c) :
    Band P (high offer pos) := by
  have fits : p+8*g.G≤c ∧ c=c ∧ c≤p+12*g.G := pos.fits
  have guard := high_bare offer
  refine ⟨rfl,rfl,left,right,off,?_,?_,?_,?_⟩
  · change g.G≤c;omega
  · change c+g.G≤p+20*g.G;omega
  · exact guard.inside (i:=c-g.G) (j:=c) (by omega) (by omega)
  · exact guard.inside (i:=c) (j:=c+g.G) (by omega) (by omega)

end
end GSH.Mixed.Trial
