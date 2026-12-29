module

public import GSH.Avoider.Local
public import GSH.Observer

@[expose] public section

/-!
The finite action of the transformation monoid on Boolean vectors.
Composition holds for arbitrary maps, including many-to-one maps.
The finite listing l used in each pushforward has no duplicates.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
variable {α Q : Type} {l : List Q}

theorem plus_zero (x : Obs Q) : plus x zero=x := by
  funext q
  simp [plus,zero]

theorem zero_plus (x : Obs Q) : plus zero x=x := by
  funext q
  simp [plus,zero]

theorem plus_comm (x y : Obs Q) : plus x y=plus y x := by
  funext q
  exact Bool.xor_comm _ _

theorem plus_assoc (x y z : Obs Q) : plus (plus x y) z=plus x (plus y z) := by
  funext q
  exact Bool.xor_assoc _ _ _

theorem plus_onto (x y : Obs Q) : ∃ z, plus x z=y := by
  refine ⟨plus x y,?_⟩
  funext q
  simp only [plus]
  cases x q <;> cases y q <;> rfl

variable [DecidableEq Q]

theorem push_zero (f : Q → Q) (l : List Q) : push f zero l=zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext q
    rw [push,ih]; simp [zero]

theorem push_identity_entry (x : Obs Q) (q : Q) (nd : l.Nodup) :
    push id x l q=if q∈l then x q else false := by
  induction l with
  | nil => simp [push,zero]
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    simp only [push,ih nd]
    by_cases hit : a=q
    · subst a; simp [fresh]
    have rev : q≠a := Ne.symm hit
    simp [hit,rev]

theorem push_identity (x : Obs Q) (nd : l.Nodup) (all : ∀ q, q∈l) :
    push id x l=x := by
  funext q
  rw [push_identity_entry _ _ nd,ite_eq_left (all q)]

theorem push_insert (f : Q → Q) (x : Obs Q) (a : Q) (l : List Q) :
    push f x (a::l)=plus (if x a then basis (f a) else zero) (push f x l) := by
  funext q
  cases h : x a <;> simp [push,h,plus,basis,zero]

theorem push_comp (f g : Q → Q) (x : Obs Q) (s : List Q)
    (nd : l.Nodup) (all : ∀ q, q∈l) :
    push g (push f x s) l=push (g ∘ f) x s := by
  induction s with
  | nil => exact push_zero _ _
  | cons a s ih =>
    rw [push_insert,push_add,ih,push_insert]
    cases h : x a
    · simp [push_zero]
    simp [push_basis g (f a) nd,all]

def multiplier (C : Machine α Q) (w : Word α) : Q → Q := fun q =>
  w.foldl C.update q

def action (C : Machine α Q) (l : List Q) (nd : l.Nodup) (all : ∀ q, q∈l) :
    Action α (Q → Q) (Obs Q) where
  prod := multiplier C
  unit := id
  mul f g := g ∘ f
  zero := zero
  plus := plus
  act x f := push f x l
  nil := rfl
  append := by
    intro u v
    funext q
    exact List.foldl_append
  id := fun x => push_identity x nd all
  action := fun x f g => push_comp f g x l nd all
  distrib := fun x y f => push_add f x y l
  origin := plus_zero
  assoc := plus_assoc

theorem multiplier_basis (C : Machine α Q) (nd : l.Nodup) (all : ∀ q, q∈l)
    (w : Word α) :
    (action C l nd all).act (basis C.start) ((action C l nd all).prod w)=basis (C.run w) := by
  change push (multiplier C w) (basis C.start) l=_
  rw [push_basis _ _ nd,ite_eq_left (all _)]
  rfl

end GSH.Avoider
