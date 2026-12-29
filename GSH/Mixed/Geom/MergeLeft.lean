module

public import GSH.Mixed.Geom.MixedGaps

@[expose] public section

/-!
Join all adjacent pads on the same left-low support before
evaluating its incidence. The left age is unchanged. The initial
zero-pad witness is simply the exposed physical seam, with no
assumptions about what the neighboring pads will be.
-/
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

theorem Sequence.prepend (seq' : Sequence K w X q) (left : B.Good K w)
    (atX : B.last R=X.first R) :
    ∃ U, U.Good K w ∧ U.run=B.run ∧ U.x=B.x ∧ U.first R=B.first R ∧
      ToHigh K w U (endAt R X q) := by
  by_cases same : B.run=X.run
  · obtain ⟨good,first,last⟩ := left.merged seq'.good atX same
    refine ⟨B.combine X,good,rfl,rfl,first,?_⟩
    cases seq' with
    | final => exact .direct last
    | @cons _ Y l m _ rest =>
      exact .pads (X:=Y) (q:=l)
        ⟨good,m.right,by change B.run.Before _;rw [same];exact m.earlier,last.trans m.junction⟩
        rest rfl
  · exact ⟨B,left,rfl,rfl,rfl,.pads (left.meet seq'.good atX same
      (Or.inr (Or.inl seq'.positive))) seq' rfl⟩

theorem group_left (offset : OffsetCovariant R) (left : B.Good K w)
    (fit : B.last R≤b) (live : b≤w.length) (pads : Iter R.pad (part w (B.last R) b)) :
    ∃ U, U.Good K w ∧ U.run=B.run ∧ U.x=B.x ∧ U.first R=B.first R ∧ ToHigh K w U b := by
  rcases gather offset K fit live pads with e|⟨X,q,s,lo,hi⟩
  · exact ⟨B,left,rfl,rfl,rfl,.direct e⟩
  rw [←hi]
  exact s.prepend left lo.symm

theorem witness (yes : F.Yes R w (2*K.pre))
    (aligned : F.Aligned R a) :
    ∃ B : Group α, B.Good K w ∧ B.run=F ∧ B.z=0 ∧ B.first R=a ∧ B.last R=a := by
  obtain ⟨x,le,eq⟩ := aligned
  refine ⟨⟨F,x,F.count R-x,0⟩,⟨yes,?_⟩,rfl,rfl,eq.symm,?_⟩
  · simp [Nat.add_sub_of_le le]
  · simpa [last] using eq.symm

end Group
end
end GSH.Mixed.Geom
