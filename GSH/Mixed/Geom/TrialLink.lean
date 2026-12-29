module

public import GSH.Mixed.Geom.TrialJoin

@[expose] public section

/-! The only arbitrary juxtaposition still to check is a
pair of views agreeing in literal prefix and suffix geometry.
The two true words from which the witnesses came can differ. -/
set_option autoImplicit false
namespace GSH.Mixed.Trial
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α V I : Type} {g : RawScale} {R : Raw α g}
    {w u z t : Word α} {p q h v : Nat} {a : Region}
    {i : V ⊕ I} {l r : I}

open Geom
variable {S K M N : Type} {D : Reading α S K V I} {E : Engine N K S M V} {T : Action α M V}
    {J : Book α V I}

def East (R : Raw α g) (r : Cut α) (w : Word α) : Prop :=
  r.apply w=r.word ∨
    ∃ j, r.front≤j ∧ j<r.word.length ∧ Fragment R r.word (r.apply w) 0 j

structure Linked (R : Raw α g) (J : Book α V I)
    (i : V ⊕ I) (l r : I) (z w : Word α) : Prop where
  use : J.use i l
  span : (J.cut l).a≤J.start i+g.limit
  positive : 0<w.length
  pads : Iter R.pad z
  view : East R (J.cut r) w

namespace Linked
variable (link : Linked R J i l r z w)
include link

theorem kept : J.permit i l := link.use.1

theorem pad :
    Iter R.pad (part ((J.cut l).join z w) (J.cut l).a ((J.cut l).resume z)) := by
  rw [Cut.pad]
  exact link.pads

theorem earlier : J.start i<(J.cut l).a := link.use.2.2

theorem close : (J.cut l).resume z<((J.cut l).join z w).length := by
  have := link.positive
  rw [Cut.full]
  omega

theorem same (r₀ : I) (entry : i=.inr r₀) :
    (J.cut r₀).word=(J.cut l).word ∧
      (J.cut r₀).apply (((J.cut l).join z w).drop (J.start i))=(J.cut l).join z w := by
  subst i
  have e := link.use.2.1.1
  have early := Nat.le_of_lt link.earlier
  change (J.cut r₀).b≤(J.cut l).a at early
  refine ⟨e,?_⟩
  have eq := congrArg (List.take (J.cut r₀).b) ((J.cut l).left z w)
  rw [List.take_take,List.take_take,Nat.min_eq_left early] at eq
  rw [Cut.apply,e,←eq]
  exact List.take_append_drop _ _

end Linked

theorem Book.view (R : Raw α g) (rec : J.tests.received r w) : East R (J.cut r) w := by
  rcases rec.2 with eq|⟨u,v,rfl,_,right⟩
  · exact .inl ((congrArg (J.cut r).apply eq).trans (J.cut r).keep)
  obtain ⟨j,front,endAt,e⟩ := Cut.extend (l:=J.cut r) right v
  have left : ((J.cut r).word.take j).length=j := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt endAt)]
  refine .inr ⟨j,front,endAt,fragment_of_take R (Nat.le_of_lt endAt) ?_⟩
  rw [e]
  exact (congrArg (fun n => ((J.cut r).word.take j++v).take n) left).symm.trans List.take_left

theorem Book.link (c : Contact J.tests R i l r u z w) : Linked R J i l r z w := by
  obtain ⟨use,e⟩ := c.sender
  have stop := Nat.le_trans (J.cut l).order (Nat.le_of_lt (J.cut l).before)
  have bound := c.bound
  rw [e,Geom.part_length _ stop] at bound
  exact ⟨use,by omega,c.receiver.1,c.pads,Book.view R c.receiver⟩

def Consistent (J : Book α V I) (R : Raw α g) (D : Reading α S K V I)
    (E : Engine N K S M V) (T : Action α M V) :=
  ∀ {i l r z w}, Linked R J i l r z w →
    E.answer T (D.start i (((J.cut l).join z w).drop (J.start i)))=
      E.answer T (D.birth r w)

theorem Consistent.joint (ok : Consistent J R D E T) : J.tests.Joint R D E T := by
  intro i l u z r w pos bound prev sent pads received
  have link := Book.link (J:=J) (R:=R) (i:=i) (l:=l) (r:=r) (u:=u) (z:=z) (w:=w)
    ⟨pos,bound,prev,sent,pads,received⟩
  have e := ok link
  rw [Cut.from_left _ _ _ (Nat.le_of_lt link.earlier),←sent.2] at e
  exact e

end
end GSH.Mixed.Trial
