module

public import GSH.Mixed.Geom.ReviewWest
public import GSH.Mixed.Geom.MergeBoth

@[expose] public section

/-! Reconstitute each of the two low halves separately,
allowing the other endpoint to move under replacement of
a unilateral prefix or suffix. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

namespace Group
variable {F G : Run α}

structure West (K : Control R) (w : Word α) (B : Group α) (a : Nat) : Prop where
  good : B.Good K w
  place : B.first R=a
  span : 98*g.base≤B.x

structure East (K : Control R) (w : Word α) (Q : Group α) (b : Nat) : Prop where
  good : Q.Good K w
  place : Q.last R=b
  span : 98*g.base≤Q.y

theorem West.past (left : West K w B a) : B.run.lo+2*K.pre+2*g.d≤a := by
  have := K.margins
  have := g.positive
  have := left.place
  have := left.good.bounds
  have := Good.left_length B R
  have := left.span
  have := Nat.le_mul_of_pos_right B.x left.good.1.positive
  omega

theorem West.forward (left : West K w B a) (u : Fragment R w w' 0 a) :
    ∃ X, West K w' X a ∧ Stem B.run X.run ∧ X.x=B.x ∧ X.last R=a := by
  obtain ⟨G,pair,yes,live⟩ := u.stem left.good.1 (by
    have := left.place;have := left.good.bounds;omega) left.past
  have atX : G.pos R B.x=a := (pair.pos R B.x).trans left.place
  have fit : B.x≤G.count R := by
    change B.x≤(G.hi-G.start R)/G.q
    rw [Nat.le_div_iff_mul_le yes.positive]
    unfold Run.pos at atX
    omega
  let X : Group α := ⟨G,B.x,G.count R-B.x,0⟩
  refine ⟨X,⟨⟨yes,?_⟩,atX,left.span⟩,pair,rfl,?_⟩
  · simp [X,Nat.add_sub_of_le fit]
  simpa [X,last] using atX

theorem East.future (right : East K w Q b) : b+2*K.pre+2*g.d≤Q.run.hi := by
  have := K.margins
  have := g.positive
  have := right.place
  have := right.good.bounds
  have := right.good.right_length
  have := right.span
  have := Nat.le_mul_of_pos_right Q.y right.good.1.positive
  omega

theorem East.shift (right : East K w Q b) (u : Slide R w w' b c) :
    ∃ X, East K w' X c ∧ Rim b c Q.run X.run ∧ X.y=Q.y ∧ X.first R=c := by
  have := right.good.bounds
  have := right.place
  have := right.future
  obtain ⟨G,pair,yes,lo⟩ := u.rim right.good.1 (by omega) (by omega)
  have := pair.right
  have full : G.Yes R w' (2*K.pre) := Run.support_size yes.support (by omega)
  have := K.margins
  have stop := pair.stop u.cov right.good.1 (by omega) yes
    (by have := full.offset;have := full.small;omega)
  have eq : G.stop R=c+Q.y*G.q := by
    rw [←pair.period]
    have := right.good.right_length
    omega
  have fit : Q.y≤G.count R := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_lt_mul_of_pos_right h yes.positive
    have := full.offset
    have := full.small
    have := Nat.mul_le_mul_right G.q (show G.count R+1≤Q.y by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    unfold Run.stop Run.pos at eq
    omega
  have point : G.pos R (G.count R-Q.y)=c := by
    unfold Run.stop at eq
    rw [G.pos_diff R (Nat.sub_le (G.count R) Q.y),
        show G.count R-(G.count R-Q.y)=Q.y by omega] at eq
    omega
  let X : Group α := ⟨G,G.count R-Q.y,Q.y,0⟩
  refine ⟨X,⟨⟨full,?_⟩,?_,right.span⟩,pair,rfl,point⟩
  · simp [X,Nat.sub_add_cancel fit]
  simpa [X,last] using point

end Group
end
end GSH.Mixed.Geom
