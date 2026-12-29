module

public import GSH.Mixed.Geom.MergeRight

@[expose] public section

/-!
Grouping between dissimilar low endpoints. The outer ages
are those of the given aligned witnesses, while all physical
pads on the endpoint groups are counted there. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

namespace Group
variable {B Q X : Group α} {a b : Nat} {q : List (Group α)}

theorem Good.join_after (left : B.Good K w) (right : Q.Good K w)
    (exposed : 98*g.base≤B.x) (different : B.run≠Q.run)
    (join : B.last R=Q.first R) : Meets K w B Q := by
  have := K.scales
  have := K.wide
  have := Nat.le_mul_of_pos_right B.x left.1.positive
  have := Good.left_length B R
  have := left.bounds
  have := right.bounds
  by_cases same : B.run.lo=Q.run.lo
  · exact (different (left.1.same_start right.1 (by omega) (by omega) same)).elim
  by_cases earlier : Q.run.Before B.run
  · have := right.1.ordered left.1 (by omega) earlier
    omega
  exact ⟨left,right,by unfold Run.Before at *;omega,join⟩

theorem ToHigh.attach (h : ToHigh K w B (Q.first R))
    (left : B.Good K w) (right : Q.Good K w)
    (exposed : 98*g.base≤B.x) (different : B.run≠Q.run) :
    ∃ Z, Z.Good K w ∧ Z.run=Q.run ∧ Z.y=Q.y ∧ Z.last R=Q.last R ∧ Between K w B Z := by
  cases h with
  | direct e =>
    exact ⟨Q,right,rfl,rfl,rfl,.direct (left.join_after right exposed different e)⟩
  | @pads X q adj sq last =>
    obtain ⟨Z,good,eq,y,ex,s⟩ := sq.append right ((terminal_last R X q).trans last)
    refine ⟨Z,good,eq,y,ex,?_⟩
    cases s with
    | direct e =>
      exact .direct (left.join_after good exposed (by rw [eq];exact different)
        (adj.junction.trans e.symm))
    | @pads Y u atY sy final =>
      have := sq.good.bulky sq.positive
      have := sy.good.bulky sy.positive
      have := sq.good.bounds
      have := sy.good.bounds
      have same : Y.run=X.run := sy.good.1.unique sq.good.1 (by omega)
      have start : Meets K w B Y :=
        ⟨left,sy.good,by rw [same];exact adj.earlier,adj.junction.trans atY.symm⟩
      exact .pads start sy final

theorem group_both (offset : OffsetCovariant R) (left : B.Good K w) (right : Q.Good K w)
    (exposed : 98*g.base≤B.x) (different : B.run≠Q.run)
    (fit : B.last R≤Q.first R) (pads : Iter R.pad (part w (B.last R) (Q.first R))) :
    ∃ U Z, U.Good K w ∧ Z.Good K w ∧ U.run=B.run ∧ Z.run=Q.run ∧
      U.x=B.x ∧ Z.y=Q.y ∧ U.first R=B.first R ∧ Z.last R=Q.last R ∧ Between K w U Z := by
  obtain ⟨U,good,e,age,first,route⟩ :=
    group_left offset left fit (by have := right.bounds;omega) pads
  obtain ⟨Z,h,eq,y,ex,dist⟩ := route.attach good right (age.symm ▸ exposed)
    (by rw [e];exact different)
  exact ⟨U,Z,good,h,e,eq,age,y,first,ex,dist⟩

end Group
end
end GSH.Mixed.Geom
