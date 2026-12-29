module

public import GSH.Mixed.Geom.TrialHigh

@[expose] public section

/-! Actual low divisions have both aligned endpoints and
leave a witnessed right failure, or the true word end. -/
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

open GSH.High
variable {A : Barrier} {f : Line α} {x y copies : Nat}

theorem low_in_view (offer : (R.layout w).Offers (.low A)) :
    min w.length (A.hi+g.base)≤(Region.low A).need g w.length ∧
    A.hi≤(Region.low A).need g w.length ∧ (Region.low A).need g w.length≤w.length := by
  have := ((R.layout w).sized A offer.1).within
  have := g.big
  cases h : A.bulky with
  | true => simp only [Region.need,h,ite_true]; omega
  | false =>
    have width := (offer.2 h).1.2
    simp only [Region.need,h,Bool.false_eq_true,ite_false]
    omega

def low (offer : (R.layout w).Offers (.low A)) (placed : R.Low w A q f x y copies) : Cut α :=
  have endAt := low_in_view offer
  have order := placed.chain
  have := g.thick
  ⟨w,R.spot A f q x,R.spot A f q (x+copies*g.period),(.low A : Region).need g w.length,
    .low,order.2.1,by omega,by omega,endAt.2.2⟩

theorem low_place (offer : (R.layout w).Offers (.low A)) (placed : R.Low w A q f x y copies) :
    (low offer placed).place R (.low A) := ⟨.low placed,rfl,Nat.le_refl _⟩

def aligned (A : Barrier) (q : Nat) (f : Line α) (x y copies : Nat) : Group α :=
  ⟨⟨A.lo,A.hi,q,f⟩,x,y,copies⟩

theorem low_good (K : Control R) (placed : R.Low w A q f x y copies) :
    (aligned A q f x y copies).Good K w := by
  have := K.margins
  have := placed.ages.left
  have := placed.ages.eq
  have := Nat.le_mul_of_pos_right (R.count f q A.lo A.hi) placed.support.positive
  refine ⟨⟨placed.support,?_⟩,placed.ages.eq⟩
  change 2*K.pre≤R.count f q A.lo A.hi*q
  omega

theorem low_division (K : Control R) (offer : (R.layout w).Offers (.low A))
    (placed : R.Low w A q f x y copies) (sx : 98*g.base≤x) (sy : 98*g.base≤y) :
    Division K (low offer placed) (aligned A q f x y copies) :=
  ⟨rfl,⟨low_good K placed,rfl,sx⟩,⟨low_good K placed,rfl,sy⟩,(low_in_view offer).1⟩

theorem low_bare (offer : (R.layout w).Offers (.low A)) (narrow : A.bulky=false) :
    Bare R w (A.lo-3*g.G) (A.hi+3*g.G) (4000*g.base) := by
  apply bare
  intro B member large
  have apart := (offer.2 narrow).2 B member large
  unfold Barrier.Separate at apart
  omega

end
end GSH.Mixed.Trial
