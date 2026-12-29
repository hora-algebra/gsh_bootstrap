module

public import GSH.Mixed.Geom.ReviewLow

@[expose] public section

/-! At two low halves the maximal extensions may or may
not be the same. A pad path on a common support cannot
leave it, since each positive group is long. -/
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

theorem West.attach (left : West K w B a) (cov : OffsetCovariant R)
    (atA : B.last R=a) (fit : a≤b) (live : b≤w.length)
    (pads : Iter R.pad (part w a b)) :
    ∃ U, West K w U a ∧ U.run=B.run ∧ U.x=B.x ∧ ToHigh K w U b := by
  obtain ⟨U,good,e,age,first,route⟩ :=
    group_left cov left.good (by omega) live (by rwa [atA])
  exact ⟨U,⟨good,first.trans left.place,age.symm ▸ left.span⟩,e,age,route⟩

theorem East.attach (right : East K w Q b) (cov : OffsetCovariant R)
    (atB : Q.first R=b) (fit : a≤b) (pads : Iter R.pad (part w a b)) :
    ∃ Z, East K w Z b ∧ Z.run=Q.run ∧ Z.y=Q.y ∧ ToLow K w a Z := by
  obtain ⟨Z,good,e,age,last,route⟩ :=
    group_right (a:=a) cov right.good (by omega) (by rwa [atB])
  exact ⟨Z,⟨good,last.trans right.place,age.symm ▸ right.span⟩,e,age,route⟩

theorem ToHigh.captured (link : ToHigh K w B b) (endAt : b≤B.run.hi) :
    B.last R=b := by
  cases link with
  | direct e => exact e
  | @pads X q adj seq last =>
    have := adj.left.bounds
    have := adj.right.bounds
    have := adj.junction
    have := seq.within (Q:=X) (by simp)
    have := seq.good.bulky seq.positive
    have same := adj.left.1.unique adj.right.1 (by omega)
    have early := adj.earlier
    rw [same] at early
    exact (Nat.lt_irrefl _ early).elim

theorem Good.same_y (a : B.Good K w) (b : Q.Good K w)
    (same : B.run=Q.run) (last : B.last R=Q.last R) : B.y=Q.y := by
  have e := a.ages.2
  rw [same,last,b.ages.2] at e
  omega

theorem contact (left : West K w B a) (right : East K w Q b)
    (cov : OffsetCovariant R) (atA : B.last R=a) (atB : Q.first R=b)
    (fit : a≤b) (pads : Iter R.pad (part w a b)) :
    ∃ U Z, West K w U a ∧ East K w Z b ∧ U.run=B.run ∧ Z.run=Q.run ∧
      U.x=B.x ∧ Z.y=Q.y ∧ (U=Z ∨ Between K w U Z) := by
  by_cases same : B.run=Q.run
  · have := right.good.bounds
    obtain ⟨U,h,e,x,route⟩ := left.attach cov atA fit (by omega) pads
    have live : b≤U.run.hi := by rw [e,same];omega
    have last := route.captured live
    have y := h.good.same_y right.good (e.trans same) (last.trans right.place.symm)
    exact ⟨U,U,h,⟨h.good,last,y.symm ▸ right.span⟩,e,e.trans same,x,y,.inl rfl⟩
  obtain ⟨U,Z,h,j,e,f,x,y,first,last,route⟩ :=
    group_both cov left.good right.good left.span same (by omega) (by rwa [atA,atB])
  exact ⟨U,Z,⟨h,first.trans left.place,x.symm ▸ left.span⟩,
    ⟨j,last.trans right.place,y.symm ▸ right.span⟩,e,f,x,y,.inr route⟩

end Group
end
end GSH.Mixed.Geom
