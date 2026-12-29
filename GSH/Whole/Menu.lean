module

public import GSH.Mixed.Geom.TrialLink

@[expose] public section

set_option autoImplicit false
namespace GSH.Whole
open GSH.Avoider GSH.Pay GSH.Mixed GSH.Mixed.Trial
open scoped Classical
noncomputable section

variable {A V I K S N M : Type} {g : RawScale} {R : Raw A g}
    {w u z : Word A} {a : Region}
    {T : Action A M V} {E : Engine N K S M V}
    {root : Word A → Cursor K S}

/-- A cut remembers the starting value on its complete witness word.
The index type need not be finite. Factor lengths are bounded independently. -/
structure Menu (A V I : Type) where
  cut : I → Trial.Cut A
  input : I → V

namespace Menu
variable (U : Menu A V I)

def book : Book A V I where
  cut := U.cut
  permit i l := Sum.elim id U.input i=U.input l

def reading (root : Word A → Cursor K S) : Reading A S K V I where
  root := root
  birth l w := (root ((U.cut l).apply w)).atValue (U.input l)

def Available (R : Raw A g) : Prop :=
  ∀ (w : Word A) (a : Region), (R.layout w).Offers a →
    ∀ x, ∃ l, (U.cut l).word=w ∧ U.input l=x ∧ (U.cut l).place R a

def supply (ready : U.Available R) : Trial.Supply U.book R where
  admissible _ _ _ := True
  initial _ _ := trivial
  choose := by
    intro w p q i a next _ _
    obtain ⟨l,e,origin,slot⟩ := ready w a next.openRegion (Sum.elim id U.input i)
    exact ⟨l,e,origin.symm,slot,trivial⟩

def Joins (R : Raw A g) (root : Word A → Cursor K S)
    (E : Engine N K S M V) (T : Action A M V) : Prop :=
  ∀ (l r : I) (z w : Word A), 0<w.length → Iter R.pad z → Trial.East R (U.cut r) w →
    E.answer T ((root ((U.cut l).join z w)).atValue (U.input l))=
      E.answer T ((root ((U.cut r).apply w)).atValue (U.input r))

variable {U}

theorem joint (joined : U.Joins R root E T) :
    Trial.Consistent U.book R (U.reading root) E T := by
  intro i l r z w h
  have eq := joined l r z w h.positive h.pads h.view
  have origin : Sum.elim id U.input i=U.input l := h.kept
  cases i with
  | inl x =>
    change x=U.input l at origin
    subst x
    exact eq
  | inr k =>
    change U.input k=U.input l at origin
    have e := (h.same k rfl).2
    change E.answer T ((root ((U.book.cut k).apply _)).atValue (U.input k))=_
    rw [e,origin]
    exact eq

end Menu

end
end GSH.Whole
