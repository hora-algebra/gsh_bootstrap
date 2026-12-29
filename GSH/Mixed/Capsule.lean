module

public import GSH.Mixed.PacketListed

@[expose] public section

/-!
A finite right scan, along with the complete transformation made
by an arbitrary word. The latter is the register used for the
interrogated prefixes in Chapter 27.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Stages (listed_pi listed_inj)
open scoped Classical
noncomputable section
universe z y v

theorem arrows {I D : Type} (i : Listed I) (d : Listed D) : Listed (I → D) :=
  listed_pi i (fun _ => d)

theorem sets {I : Type} (i : Listed I) : Listed (I → Prop) :=
  arrows i PacketSpec.props

structure Capsule (A : Type) where
  State : Type
  small : Listed State
  nil : State
  add : A → State → State

variable {A B I : Type} {R : Sort z} {S : Sort y}

namespace Capsule
variable (C : Capsule A) (D : Capsule A)

def act (x : List A) (s : C.State) : C.State := x.foldr C.add s
def read (x : List A) : C.State := C.act x C.nil

@[simp] theorem act_nil (s : C.State) : C.act [] s=s := rfl
@[simp] theorem act_cons (a : A) (x : List A) (s : C.State) :
    C.act (a::x) s=C.add a (C.act x s) := rfl
@[simp] theorem act_append (x y : List A) (s : C.State) :
    C.act (x++y) s=C.act x (C.act y s) := by simp [act]
@[simp] theorem read_nil : C.read []=C.nil := rfl
@[simp] theorem read_cons (a : A) (x : List A) :
    C.read (a::x)=C.add a (C.read x) := rfl
theorem read_append (x y : List A) : C.read (x++y)=C.act x (C.read y) :=
  C.act_append x y C.nil

theorem functions : Listed (C.State → C.State) := arrows C.small C.small

def capture : Capsule A where
  State := C.State → C.State
  small := C.functions
  nil := id
  add a f := C.add a ∘ f

@[simp] theorem capture_read (x : List A) : C.capture.read x=C.act x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [read_cons,ih]; rfl

def still (A : Type) : Capsule A where
  State := Unit
  small := ⟨[()],by simp⟩
  nil := ()
  add _ _ := ()

def pair : Capsule A where
  State := C.State × D.State
  small := C.small.prod D.small
  nil := (C.nil,D.nil)
  add a s := (C.add a s.1,D.add a s.2)

@[simp] theorem pair_read (x : List A) : (C.pair D).read x=(C.read x,D.read x) := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [read_cons,ih]; rfl

def all (h : Listed I) (F : I → Capsule A) : Capsule A where
  State := (i : I) → (F i).State
  small := listed_pi h (fun i => (F i).small)
  nil i := (F i).nil
  add a f i := (F i).add a (f i)

@[simp] theorem all_read (h : Listed I) (F : I → Capsule A) (x : List A) (i : I) :
    (all h F).read x i=(F i).read x := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg ((F i).add a) ih

/-- Residual from a marked prefix, queried with an arbitrary continuation. -/
def Holds (f : List A → R) : Prop :=
  ∀ ⦃x y⦄, C.read x=C.read y → f x=f y
theorem holds_read : C.Holds C.read := fun _ _ e => e

def View (x y : List A) : Prop := C.act x=C.act y
theorem View.after {C : Capsule A} {x y : List A} (h : C.View x y) (w : List A) :
    C.View (x++w) (y++w) :=
  funext fun s => by rw [act_append,act_append,h]
theorem View.answer {C : Capsule A} {x y : List A} (h : C.View x y)
    {f : List A → R} (ok : C.Holds f) (w : List A) : f (x++w)=f (y++w) :=
  ok (by rw [read_append,read_append,h])

theorem combine {f : List A → R} {g : List A → S} (p : C.Holds f)
    (q : D.Holds g) {U : Sort v} (k : R → S → U) :
    (C.pair D).Holds (fun x => k (f x) (g x)) := by
  intro x y h
  rw [pair_read,pair_read] at h
  dsimp only
  rw [p (congrArg Prod.fst h),q (congrArg Prod.snd h)]

end Capsule

/-- Arbitrary output sorts are allowed. Only finitely many different
answers actually arise. -/
def Observable (f : List A → R) : Prop := ∃ C : Capsule A, C.Holds f

/-- Substitution into a finite right scan. -/
def Passes (F : List A → List B) : Prop :=
  ∀ C : Capsule B, Observable (fun x => C.read (F x))

namespace Observable
variable {U : Sort v} {f : List A → R} {g : List A → S}

theorem fixed (a : R) : Observable (fun _ : List A => a) :=
  ⟨Capsule.still A,fun _ _ _ => rfl⟩

theorem of_read (C : Capsule A) : Observable C.read :=
  ⟨C,C.holds_read⟩

theorem map (ok : Observable f) (k : R → U) : Observable (fun x => k (f x)) := by
  obtain ⟨C,y⟩ := ok
  exact ⟨C,fun _ _ h => congrArg k (y h)⟩

theorem two (ok : Observable f) (ok' : Observable g) (k : R → S → U) :
    Observable (fun x => k (f x) (g x)) := by
  obtain ⟨C,x⟩ := ok
  obtain ⟨D,y⟩ := ok'
  exact ⟨_,C.combine D x y k⟩

theorem families (hi : Listed I) {f : List A → I → R}
    (ok : ∀ i, Observable (fun x => f x i)) : Observable f := by
  let C i := (ok i).choose
  refine ⟨Capsule.all hi C,?_⟩
  intro x y h
  funext i
  apply (ok i).choose_spec
  simpa only [Capsule.all_read] using congrFun h i

theorem via {F : List B → List A} (ok : Observable f) (p : Passes F) :
    Observable (fun x => f (F x)) := by
  obtain ⟨C,y⟩ := ok
  obtain ⟨D,q⟩ := p C
  exact ⟨D,fun _ _ e => y (q e)⟩

end Observable

namespace Passes

theorem comp {D : Type} {F : List B → List D} {G : List A → List B}
    (a : Passes F) (b : Passes G) : Passes (fun x => F (G x)) :=
  fun C => (a C).via b

theorem single (g : A → List B) : Passes (fun x => x.flatMap g) := by
  intro C
  let D : Capsule A := ⟨C.State,C.small,C.nil,fun a => C.act (g a)⟩
  have t (x : List A) : D.read x=C.read (x.flatMap g) := by
    induction x with
    | nil => rfl
    | cons a x ih => rw [Capsule.read_cons,ih,List.flatMap_cons,Capsule.read_append]
  exact ⟨D,fun x y h => (t x).symm.trans (h.trans (t y))⟩

end Passes
end
end GSH.Mixed.Cold
