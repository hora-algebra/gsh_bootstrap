module

public import GSH.FineSignal.Bundle

@[expose] public section

/-!
Separate diagonal tests. The label in an asserted self-pair must
belong to a different group from the label of the agreeing tag.
Both narrow layer tests then use only their designated arm.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scheme
open Pack Signals Count
variable {L H D : Type} {r : Int}
variable (S : Scheme L H D r)

noncomputable def preliminary (z : S.Vec) : Answer L :=
  S.tuples.forget (S.tuples.read z)
noncomputable def claim (t : S.T) : Answer L := S.tuples.forget (S.tuples.claim t)

def signal (z : S.Vec) (a : L) :=
  S.preliminary z=some (a,a) ∧ ∀ w, S.hits false (S.extra z) (S.owner a) w a

def leftChecks (t : S.T) (x : S.Vec) (p : Answer L) (test : L → Bool → Prop) :=
  S.claim t=p ∧ ∀ a, p=some (a,a) →
    S.owner a≠S.group t ∧ (S.hits false (S.extra x) (S.owner a) false a ↔ test a false)

def rightChecks (t : S.T) (y : S.Vec) (p : Answer L) (test : L → Bool → Prop) :=
  S.claim t=p ∧ ∀ a, p=some (a,a) →
    S.owner a≠S.group t ∧ (S.hits false (S.extra y) (S.owner a) true a ↔ test a true)

def matching (z : S.Vec) (a : L) (w : Bool) := S.hits false (S.extra z) (S.owner a) w a

variable {S} {x y z : S.Vec} {a : L} {t u : S.T}
    {p : Answer L} {test : L → Bool → Prop}

theorem unique (x : S.Vec) {a b : L} (a' : S.signal x a) (b' : S.signal x b) : a=b :=
  (Prod.mk.inj (Option.some.inj (a'.1.symm.trans b'.1))).1

theorem unequal (n : t≠u) (common : S.label t=S.label u)
    (l : S.Lhs t x) (h : S.Rhs u y)
    (e : ∀ i, Close (S.base.B i) r (x i+y i) (z i)) :
    S.signal z (S.label t) := by
  refine ⟨?_,fun w => primary n common l.2 h.2 (fun i => e (.inr i)) w⟩
  unfold preliminary
  rw [S.tuples.cross n l h e]
  change some (S.label t,S.label u)=_
  rw [common]

theorem intended (l : S.Lhs t x) (h : S.Rhs t y)
    (away : ∀ a, S.preliminary (valSum x y)=some (a,a) → S.owner a≠S.group t) :
    S.leftChecks t x (S.preliminary (valSum x y)) (S.matching (valSum x y)) ∧
    S.rightChecks t y (S.preliminary (valSum x y)) (S.matching (valSum x y)) := by
  have eq : S.claim t=S.preliminary (valSum x y) :=
    congrArg S.tuples.forget (S.tuples.agree l h).2.1.symm
  refine ⟨⟨eq,fun a e => ⟨away a e,?_⟩⟩,⟨eq,fun a e => ⟨away a e,?_⟩⟩⟩
  · exact iff_of_eq (congrFun (exactR h.2 (away a e) (S.extra x) false).symm a)
  · exact iff_of_eq (congrFun (exactL l.2 (away a e) (S.extra y) false).symm a)

theorem verified (l : S.Lhs t x) (h : S.Rhs t y)
    (le : S.leftChecks t x p test) (ri : S.rightChecks t y p test) :
    S.signal (valSum x y) a ↔ p=some (a,a) ∧ ∀ w, test a w := by
  have eq : S.preliminary (valSum x y)=p :=
    (congrArg S.tuples.forget (S.tuples.agree l h).2.1).trans le.1
  rw [signal,eq]
  apply and_congr_right
  intro e
  apply forall_congr'
  intro w
  cases w
  · have hit := le.2 a e
    exact (iff_of_eq (congrFun (exactR h.2 hit.1 (S.extra x) false) a)).trans hit.2
  · have hit := ri.2 a e
    exact (iff_of_eq (congrFun (exactL l.2 hit.1 (S.extra y) false) a)).trans hit.2

end GSH.FineSignal.Scheme
