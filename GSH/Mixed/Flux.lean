module

public import GSH.Mixed.Search

@[expose] public section

/-!
Regularity of an unbounded sequence of consecutive tests.
Each block can use a regular property of *both* outer
contexts, not only a property of the block itself. A phase
in the right scan retains a predicate on the completed
prefix, an unfinished part of the current block and the
suffix beyond this very sequence.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {A : Type} {P : List A → List A → List A → Prop}


inductive Flux (P : List A → List A → List A → Prop) :
    List A → List A → List A → Prop
  | nil (x z : List A) : Flux P x [] z
  | add {x u v z} (active : u≠[]) (yes : P x u (v++z))
      (tail : Flux P (x++u) v z) : Flux P x (u++v) z

namespace Flux
variable {x b y z : List A} {a : A}

def Seeking (P : List A → List A → List A → Prop) (x b y z : List A) :=
  ∃ u v, y=u++v ∧ u≠[] ∧ P x (b++u) (v++z) ∧ Flux P (x++(b++u)) v z

theorem seeking : Flux P x y z ↔ y=[] ∨ Seeking P x [] y z := by
  constructor
  · intro h
    cases h with
    | nil => exact Or.inl rfl
    | add a p w => exact Or.inr ⟨_,_,rfl,a,p,w⟩
  rintro (rfl|⟨u,v,rfl,m,p,r⟩)
  · exact .nil _ _
  exact .add m p r

theorem void : ¬Seeking P x b [] z := by
  rintro ⟨u,v,h,l,_⟩
  exact l (List.append_eq_nil_iff.mp h.symm).1

theorem step : Seeking P x b (a::y) z ↔
    Seeking P x (b++[a]) y z ∨
    P x (b++[a]) (y++z) ∧ Flux P (x++(b++[a])) y z := by
  constructor
  · rintro ⟨u,v,h,e,p,r⟩
    cases u with
    | nil => contradiction
    | cons c u =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      by_cases k : u=[]
      · subst u;exact Or.inr ⟨p,r⟩
      exact Or.inl ⟨u,v,rfl,k,by rw [List.append_assoc];exact p,
        by rw [List.append_assoc];exact r⟩
  rintro (⟨u,v,rfl,_,p,r⟩|⟨p,r⟩)
  · rw [List.append_assoc] at p r
    exact ⟨a::u,v,rfl,List.cons_ne_nil _ _,p,r⟩
  exact ⟨[a],y,rfl,List.cons_ne_nil _ _,p,r⟩

variable (C : Capsule A) (P)

abbrev Works := C.State → C.State
abbrev Phase := Works C → Works C → C.State → Prop
abbrev Cache := Works C × Prop × Phase C

def test (x b z : C.State) :=
  ∃ u v w, C.read u=x ∧ C.read v=b ∧ C.read w=z ∧ P u v w

def gate : Capsule A where
  State := Cache C
  small := C.functions.prod (PacketSpec.props.prod (arrows C.functions
    (arrows C.functions (sets C.small))))
  nil := (id,True,fun _ _ _ => False)
  add a k :=
    (C.add a ∘ k.1,False,fun x b z =>
      let n := b ∘ C.add a
      k.2.2 x n z ∨
      test P C (x C.nil) (n C.nil) (k.1 z) ∧
        (k.2.1 ∨ k.2.2 (x ∘ n) id z))

theorem acts (y : List A) :
    ((gate P C).read y : Cache C).1=C.act y := by
  induction y with
  | nil => rfl
  | cons a y ih =>
    rw [Capsule.read_cons]
    change C.add a ∘ (((gate P C).read y : Cache C).1)=_
    rw [ih];rfl

theorem empty (y : List A) :
    ((gate P C).read y : Cache C).2.1 ↔ y=[] := by
  cases y with
  | nil => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | cons a y => exact ⟨False.elim,fun h => (List.cons_ne_nil a y h).elim⟩

variable {C P}
theorem tested (h : C.Reads3 P) : test P C (C.read x) (C.read b) (C.read z) ↔ P x b z := by
  constructor
  · rintro ⟨u,v,w,e,f,g,k⟩
    exact (Iff.of_eq (h e f g)).mp k
  exact fun p => ⟨x,b,z,rfl,rfl,rfl,p⟩

theorem compute (h : C.Reads3 P) (x b y z : List A) :
    ((gate P C).read y : Cache C).2.2 (C.act x) (C.act b) (C.read z) ↔ Seeking P x b y z := by
  induction y generalizing x b with
  | nil => exact ⟨False.elim,fun w => (void w).elim⟩
  | cons a y ih =>
    have append (u v : List A) : C.act u ∘ C.act v=C.act (u++v) :=
      funext fun _ => (C.act_append ..).symm
    have one : C.add a=C.act [a] := rfl
    have zero : (id : C.State → C.State)=C.act [] := rfl
    rw [Capsule.read_cons,step,seeking]
    let k : Cache C := (gate P C).read y
    change (k.2.2 _ (C.act b ∘ C.add a) _ ∨
      test P C (C.read x) ((C.act b ∘ C.add a) C.nil) (k.1 (C.read z)) ∧
      (k.2.1 ∨ k.2.2 (C.act x ∘ (C.act b ∘ C.add a)) id _)) ↔ _
    dsimp only [k]
    rw [one,append,append,zero,acts,←C.read_append,empty,ih,ih]
    exact or_congr Iff.rfl (and_congr (tested h) Iff.rfl)

theorem recognizes (h : C.Reads3 P) (x y z : List A) :
    Flux P x y z ↔
      ((gate P C).read y : Cache C).2.1 ∨
      ((gate P C).read y : Cache C).2.2 (C.act x) id (C.read z) := by
  rw [seeking,empty]
  exact or_congr Iff.rfl (compute h x [] y z).symm

end Flux

theorem Tri.flux (h : Tri P) : Tri (Flux P) := by
  obtain ⟨C,e⟩ := h
  have read : Tri (fun x (_ _ : List A) => C.act x) := by
    apply Tri.source
    rw [←show C.capture.read=C.act from funext C.capture_read]
    exact Observable.of_read C.capture
  apply ((read.two (Tri.central (Observable.of_read (Flux.gate P C))) Prod.mk).two
    (Tri.target (Observable.of_read C)) Prod.mk).by_equal
  intro x y z u v w k
  obtain ⟨a,b⟩ := Prod.mk.inj k
  obtain ⟨a,c⟩ := Prod.mk.inj a
  rw [Flux.recognizes e,Flux.recognizes e,a,b,c]

end
end GSH.Mixed.Cold
