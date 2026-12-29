module

public import GSH.Mixed.BlockCount

@[expose] public section

/-!
Changing a site into a paid hit preserves all labels strictly
before that site. Its new label is the actual arrival number,
including the possible extra visit at a shortened last step.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}


theorem attended_same {P Q : Line} {i j : Nat} (h : P.Exposed Q j)
    (past : i≤j) : Attend P i ↔ Attend Q i := by
  have := h.live
  have := h.other
  constructor
  · rintro ⟨_,n,k⟩
    exact ⟨by omega,n,((h.visits n).eq (by omega)).symm.trans k⟩
  rintro ⟨_,n,k⟩
  have w := h.visits n
  unfold Seen at w
  exact ⟨by omega,n,by omega⟩


namespace Journal
variable {w t r : Journal α M D d} {x y z : Tape α M D d} {i j k m n : Nat}


theorem exposed {P Q : Line} (h : P.Exposed Q i)
    (past : ∀j,j≤i → (Paid w j ↔ Paid t j)) :
    (route P w).Exposed (route Q t) i := by
  refine ⟨h.live,h.other,h.same,?_,h.theta,h.delay⟩
  intro j old
  simp only [route,h.same _ old,h.post _ old,propext (past _ old)]

structure Extended (w t : Journal α M D d) (q : Nat) : Prop where
  positive : 0<q
  same : erase w=erase t
  tags : ∀ i, Paid t i ↔ Paid w i ∨ i=q

namespace Extended
variable {q : Nat}

theorem write (w : Journal α M D d) (x : Tape α M D d) (a : α) (y : Tape α M D d) :
    Extended (w++plain (x++[.letter a])++plain y)
      (w++finish (x++[.letter a])++plain y) (headAt w+headAt x+1) := by
  refine ⟨by omega,by simp only [erase_add,returns,erase_finish],?_⟩
  intro i
  rw [full,full,full,added]

variable (e : Extended w t q)
include e

theorem past {P : Line} (h : q<P.bound) :
    (route P w).Exposed (route P t) (q-1) := by
  have := e.positive
  refine exposed ⟨by omega,by omega,fun _ _ => rfl,fun _ _ => rfl,
    fun _ => .inl rfl,rfl⟩ ?_
  intro i b
  rw [e.tags]
  exact ⟨Or.inl,fun p => p.elim id (by omega)⟩

theorem receipt {P : Line} (h : Alive P q) : Attend (route P t) q :=
  ⟨h.1,paid_site P h ((e.tags _).mpr (.inr rfl))⟩

theorem old {P : Line} (h : q<P.bound) (i0 : i<q) :
    block (route P w) i=block (route P t) i :=
  (e.past h).label ((e.past h).pick 0) (by omega)

theorem retained {P : Line} (h : q<P.bound) (i0 : i<q) :
    Attend (route P w) i ↔ Attend (route P t) i :=
  attended_same (e.past h) (by omega)

theorem elapsed {P : Line} (h : Alive P q) :
    block (route P t) q=(route P w).arrival (P.pick 0) q := by
  obtain ⟨f,j,w⟩ := e.receipt h
  have m := (e.past h.1).earlier ((e.past h.1).pick 0) (show q≤q-1+1 by omega)
  rw [block,←(route P t).ordinary_arrival f w,Line.arrival,Line.arrival,←m];rfl

end Extended
end Journal
end
end GSH.Mixed.Cold
