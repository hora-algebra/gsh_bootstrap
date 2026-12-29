module

public import GSH.Mixed.Geom.MergeLeft

@[expose] public section

/-! The corresponding grouping at a receiving low. The right
age is unchanged even if only part of the pad list merges. -/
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
namespace Sequence
variable (seq' : Sequence K w X q)
include seq'

theorem previous :
    q=[] ∨ ∃ r, Sequence K w X r ∧ Meets K w (terminal X r) (terminal X q) := by
  induction seq' with
  | final => exact Or.inl rfl
  | @cons X Y q m pos _ ih =>
    right
    rcases ih with rfl|⟨r,short,adj⟩
    · exact ⟨[],.final m.left pos,m⟩
    · exact ⟨Y::r,.cons m pos short,adj⟩

theorem append (right : Q.Good K w)
    (endAt : (terminal X q).last R=Q.first R) :
    ∃ Z, Z.Good K w ∧ Z.run=Q.run ∧ Z.y=Q.y ∧ Z.last R=Q.last R ∧
      ToLow K w (X.first R) Z := by
  let Y := terminal X q
  have good : Y.Good K w := seq'.end_good.1
  by_cases same : Y.run=Q.run
  · obtain ⟨valid,first,last⟩ := good.merged right endAt same
    refine ⟨Y.combine Q,valid,same,rfl,last,?_⟩
    rcases seq'.previous with rfl|⟨r,short,adj⟩
    · exact .direct first
    · exact .pads rfl short ⟨adj.left,valid,adj.earlier,adj.junction.trans first.symm⟩
  · exact ⟨Q,right,rfl,rfl,rfl,.pads rfl seq'
      (good.meet right endAt same (Or.inl seq'.end_good.2))⟩

end Sequence

theorem group_right (offset : OffsetCovariant R) (right : Q.Good K w)
    (fit : a≤Q.first R) (pads : Iter R.pad (part w a (Q.first R))) :
    ∃ Z, Z.Good K w ∧ Z.run=Q.run ∧ Z.y=Q.y ∧ Z.last R=Q.last R ∧ ToLow K w a Z := by
  rcases gather offset K fit (by have := right.bounds;omega) pads with e|⟨X,q,s,lo,hi⟩
  · exact ⟨Q,right,rfl,rfl,rfl,.direct e.symm⟩
  rw [←lo]
  exact s.append right ((terminal_last R X q).trans hi)

end Group
end
end GSH.Mixed.Geom
