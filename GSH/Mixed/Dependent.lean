module

public import GSH.Mixed.View

@[expose] public section

/-!
Substitution of a finite, possibly tape-dependent value into a
family of marked tests. Finiteness is inferred from regularity
and does not require assigning a fixed alphabet to the range.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
universe u v w
variable {A : Type} {X : Sort u} {Y : Sort v} {Z : Sort w}


variable {I : Type}

theorem Tri.bind {f : List A → List A → List A → I}
    {g : I → List A → List A → List A → X}
    (h : Tri f) (k : ∀ l, Tri (g l)) :
    Tri (fun x y z => g (f x y z) x y z) := by
  obtain ⟨C,a⟩ := h
  let decode (i : C.State) := if u : ∃ t, C.read t=i then u.choose else []
  have back (x : List A) : C.read (decode (C.read x))=C.read x := by
    have yes : ∃ t, C.read t=C.read x := ⟨_,rfl⟩
    rw [show decode _=yes.choose from dite_eq_left yes]
    exact yes.choose_spec
  let key (x y z : List A) := (C.read x,C.read y,C.read z)
  let F (v : C.State × C.State × C.State) := f (decode v.1) (decode v.2.1) (decode v.2.2)
  have keys : Tri key := ⟨C,fun _ _ _ _ _ _ e h k =>
    Prod.ext e (Prod.ext h k)⟩
  have s := Tri.families (p:=fun x y z v => g (F v) x y z)
    (C.small.prod (C.small.prod C.small)) (fun _ => k _)
  apply (keys.two s (fun r v => v r)).congr
  intro x y z
  dsimp only [F,key]
  rw [a (back x) (back y) (back z)]

theorem Span.bind {f : List A → Nat → Nat → I}
    {g : I → List A → Nat → Nat → X}
    (h : Span f) (k : ∀ l, Span (g l)) :
    Span (fun t i j => g (f t i j) t i j) :=
  h.raw.bind (g:=fun v x y z => g v (x++y++z) x.length (x++y).length)
    (fun i => (k i).raw)

theorem Pos.bind {f : List A → Nat → I}
    {g : I → List A → Nat → X}
    (h : Pos f) (k : ∀ l, Pos (g l)) :
    Pos (fun t i => g (f t i) t i) :=
  (h.left.bind (g:=fun l t i _ => g l t i) (fun l => (k l).left)).same

theorem Span.cases {f g : List A → Nat → Nat → X} {p : List A → Nat → Nat → Prop}
    (h : Span p) (a : Span f) (b : Span g) :
    Span (fun t i j => if p t i j then f t i j else g t i j) := by
  obtain ⟨C,k⟩ := h
  obtain ⟨D,l⟩ := a
  obtain ⟨E,m⟩ := b
  refine ⟨C.pair (D.pair E),?_⟩
  intro a b c x y z r s t
  simp only [Capsule.pair_read] at r s t
  have r := Prod.mk.inj r
  have s := Prod.mk.inj s
  have t := Prod.mk.inj t
  have r : _ ∧ (_ ∧ _) := ⟨r.1,Prod.mk.inj r.2⟩
  have s : _ ∧ (_ ∧ _) := ⟨s.1,Prod.mk.inj s.2⟩
  have t : _ ∧ (_ ∧ _) := ⟨t.1,Prod.mk.inj t.2⟩
  dsimp only
  have k := k r.1 s.1 t.1
  have l := l r.2.1 s.2.1 t.2.1
  have m := m r.2.2 s.2.2 t.2.2
  dsimp only at k l m
  rw [k,l,m]

end
end GSH.Mixed.Cold
