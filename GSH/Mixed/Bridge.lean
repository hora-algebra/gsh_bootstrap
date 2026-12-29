module

public import GSH.Mixed.Dependent

@[expose] public section

/-!
Composition of two ordered marks through a uniquely answering
intermediate mark, with finite information flowing in either
direction. The number of permitted marks is unrestricted.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
universe u v w
variable {A : Type} {X : Sort u} {Y : Sort v} {Z : Sort w}

variable {I J : Type}

theorem Quad.bind {f : List A → List A → List A → List A → I}
    {g : I → List A → List A → List A → List A → X}
    (h : Quad f) (k : ∀ l, Quad (g l)) :
    Quad (fun x y z w => g (f x y z w) x y z w) := by
  obtain ⟨C,a⟩ := h
  let decode (i : C.State) := if u : ∃ t, C.read t=i then u.choose else []
  have back (x : List A) : C.read (decode (C.read x))=C.read x := by
    have yes : ∃ t, C.read t=C.read x := ⟨_,rfl⟩
    rw [show decode _=yes.choose from dite_eq_left yes]
    exact yes.choose_spec
  let D := C.State × C.State × C.State × C.State
  have small : Listed D := C.small.prod (C.small.prod (C.small.prod C.small))
  let F (v : D) := f (decode v.1) (decode v.2.1) (decode v.2.2.1) (decode v.2.2.2)
  let G (v : D) := (k (F v)).choose
  have seen (v : D) : (G v).Reads4 (g (F v)) := (k _).choose_spec
  refine ⟨C.pair (Capsule.all small G),?_⟩
  intro x y z w x' y' z' w' l m n o
  simp only [Capsule.pair_read] at l m n o
  dsimp only
  rw [←a (congrArg Prod.fst l) (congrArg Prod.fst m) (congrArg Prod.fst n) (congrArg Prod.fst o),
    ←a (back x) (back y) (back z) (back w)]
  apply seen (C.read x,C.read y,C.read z,C.read w)
  · simp only [←Capsule.all_read small G,(Prod.mk.inj l).2]
  · simp only [←Capsule.all_read small G,(Prod.mk.inj m).2]
  · simp only [←Capsule.all_read small G,(Prod.mk.inj n).2]
  · simp only [←Capsule.all_read small G,(Prod.mk.inj o).2]

theorem option_eq {i j : Option I} (h : ∀ k, i=some k ↔ j=some k) : i=j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k => exact (h k).mpr rfl
  | some k => exact ((h k).mp rfl).symm

theorem Quad.bridge {f : List A → List A → List A → List A → Option I}
    {g : List A → List A → List A → Option I} (h : Quad f)
    (ok : ∀ x y z a, g x y z=some a ↔ ∃ u v, y=u++v ∧ f x u v z=some a) : Tri g := by
  obtain ⟨C,h⟩ := h
  refine ⟨C.cuts,?_⟩
  intro x y z x' y' z' a b c
  have mv {x y z x' y' z' : List A} (a : C.cuts.read x=C.cuts.read x')
      (b : C.cuts.read y=C.cuts.read y') (c : C.cuts.read z=C.cuts.read z')
      (k : I) (e : g x y z=some k) : g x' y' z'=some k := by
    obtain ⟨u,v,r,raw⟩ := (ok _ _ _ _).mp e
    obtain ⟨s,t,y₀,l,m⟩ := Capsule.relocate b r
    exact (ok _ _ _ _).mpr ⟨_,_,y₀,(h (Capsule.unmark a) l m (Capsule.unmark c)).symm.trans raw⟩
  exact option_eq (fun k => ⟨mv a b c k,mv a.symm b.symm c.symm k⟩)

theorem Span.bridge {f : List A → Nat → Nat → Nat → Option I}
    {g : List A → Nat → Nat → Option I}
    (h : Quad (fun x y z u => f (x++y++z++u) x.length (x++y).length (x++y++z).length))
    (e : ∀ t i j a, i≤j → j≤t.length → (g t i j=some a ↔
      ∃ k, i≤k ∧ k≤j ∧ f t i k j=some a)) : Span g := by
  apply h.bridge
  intro x y z a
  rw [e _ _ _ _ (by simp) (by simp)]
  constructor
  · rintro ⟨k,l,m,o⟩
    rw [List.length_append] at m
    obtain ⟨a,b,rfl,t⟩ := split y (k-x.length) (by omega)
    have r : k=(x++a).length := by rw [List.length_append];omega
    subst k
    refine ⟨a,b,rfl,?_⟩
    rw [List.append_assoc x a b]
    exact o
  rintro ⟨u,v,rfl,c⟩
  rw [←List.append_assoc x u v]
  exact ⟨(x++u).length,by simp,by simp,c⟩

theorem Span.forward {f : List A → Nat → Nat → I}
    {g : I → List A → Nat → Nat → Option J}
    {r : List A → Nat → Nat → Option J}
    (h : Span f) (v : ∀ o, Span (g o))
    (e : ∀ t i j a, i≤j → j≤t.length → (r t i j=some a ↔
      ∃ k, i≤k ∧ k≤j ∧ g (f t i k) t k j=some a)) : Span r := by
  apply bridge (f:=fun t i k j => g (f t i k) t k j) _ e
  have l : Quad (fun x y z u => f (x++y++z++u) x.length (x++y).length) := by
    simpa only [←List.append_assoc] using h.raw.tail
  exact l.bind (g:=fun a x y z u => g a (x++y++z++u) (x++y).length (x++y++z).length)
    (fun a => (v a).raw.head)

theorem Span.pull {f : List A → Nat → Nat → Option I}
    {r : List A → Nat → Option I} (h : Span f)
    (e : ∀ t i a, i≤t.length → (r t i=some a ↔ ∃ j, i≤j ∧ j≤t.length ∧ f t i j=some a)) :
    Pos r := by
  obtain ⟨C,k⟩ := h
  refine ⟨C.cuts,?_⟩
  intro x y z w a b
  have mv {x y z w : List A} (a : C.cuts.read x=C.cuts.read z)
      (b : C.cuts.read y=C.cuts.read w) {u : I}
      (p : r (x++y) x.length=some u) : r (z++w) z.length=some u := by
    obtain ⟨j,l,m,raw⟩ := (e _ _ _ (by simp)).mp p
    rw [List.length_append] at m
    obtain ⟨s,t,rfl,q⟩ := split y (j-x.length) (by omega)
    obtain ⟨a',b',w',e₁,e₂⟩ := Capsule.relocate b rfl
    have old : j=(x++s).length := by rw [List.length_append];omega
    subst w j
    rw [←List.append_assoc] at raw ⊢
    exact (e _ _ _ (by simp)).mpr ⟨(z++a').length,by simp,by simp,
      (k (Capsule.unmark a) e₁ e₂).symm.trans raw⟩
  exact option_eq (fun _ => ⟨mv a b,mv a.symm b.symm⟩)

end
end GSH.Mixed.Cold
