module

public import GSH.Mixed.Capsule

@[expose] public section

/-!
Existential marking of a gap. The empty prefix is handled
separately, so counts and jumps over coincident delimiters use
strict progress in the tape even at zero letter cost.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
noncomputable section
open scoped Classical

universe u
variable {A : Type} {Y : Sort u}

structure Table (C : Capsule A) where
  whole : C.State
  pair : C.State → C.State → Prop

namespace Capsule
variable (C D : Capsule A)
theorem tables : Listed (Table C) := by
  apply Stages.listed_inj (C.small.prod (arrows C.small (sets C.small)))
    (fun t => (t.whole,t.pair))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

def cuts : Capsule A where
  State := Table C
  small := C.tables
  nil := ⟨C.nil,fun _ _ => False⟩
  add a t :=
    ⟨C.add a t.whole,fun m n =>
      (m=C.add a C.nil ∧ n=t.whole) ∨
        ∃ u, m=C.add a u ∧ t.pair u n⟩

@[simp] theorem whole (x : List A) : (C.cuts.read x).whole=C.read x := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (C.add a) ih

theorem marked (x : List A) (m n : C.State) :
    (C.cuts.read x).pair m n ↔ ∃ y z : List A, x=y++z ∧ y≠[] ∧ m=C.read y ∧ n=C.read z := by
  induction x generalizing m with
  | nil =>
    exact ⟨fun h => h.elim,fun ⟨y,z,t,h,_⟩ => (h (List.append_eq_nil_iff.mp t.symm).1).elim⟩
  | cons a x ih =>
    change (_ ∧ n=(C.cuts.read x).whole ∨ ∃ u, m=C.add a u ∧ (C.cuts.read x).pair u n) ↔ _
    rw [C.whole]
    constructor
    · rintro (⟨h,r⟩|⟨u,h,r⟩)
      · exact ⟨[a],x,rfl,by simp,h,r⟩
      obtain ⟨y,z,t,_,rfl,e⟩ := (ih u).mp r
      exact ⟨a::y,z,congrArg (List.cons a) t,by simp,h,e⟩
    · rintro ⟨y,z,t,ne,rfl,rfl⟩
      cases y with
      | nil => contradiction
      | cons b y =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj t
        by_cases k : y=[]
        · subst y; exact .inl ⟨rfl,rfl⟩
        exact .inr ⟨C.read y,rfl,(ih _).mpr ⟨y,z,rfl,k,rfl,rfl⟩⟩

def Answers (f : List A → List A → Y) : Prop :=
  ∀ ⦃x y z w⦄, C.read x=C.read y → C.read z=C.read w → f x z=f y w

def Selected (p : List A → List A → Prop) (x : List A) : Prop :=
  ∃ y z, x=y++z ∧ y≠[] ∧ p y z

theorem mapped {x y : List A} (same : C.cuts.read x=C.cuts.read y)
    {p : List A → List A → Prop} (f : C.Answers p) (h : Selected p x) :
    Selected p y := by
  obtain ⟨a,b,tx,ne,px⟩ := h
  have m := (C.marked x (C.read a) (C.read b)).mpr ⟨a,b,tx,ne,rfl,rfl⟩
  rw [same] at m
  obtain ⟨s,t,ty,ns,e1,e2⟩ := (C.marked _ _ _).mp m
  exact ⟨s,t,ty,ns,f e1 e2 ▸ px⟩

theorem holds_selected {p : List A → List A → Prop} (h : C.Answers p) :
    C.cuts.Holds (Selected p) :=
  fun _ _ e => propext ⟨C.mapped e h,C.mapped e.symm h⟩

theorem holds_any {p : List A → List A → Prop} (h : C.Answers p) :
    C.cuts.Holds (fun x => ∃ y z, x=y++z ∧ p y z) := by
  have u (x : List A) : (∃ y z, x=y++z ∧ p y z) ↔ p [] x ∨ Selected p x := by
    constructor
    · rintro ⟨y,z,t,k⟩
      by_cases a : y=[]
      · subst y; subst x; exact .inl k
      exact .inr ⟨y,z,t,a,k⟩
    · rintro (e|⟨y,z,t,_,e⟩)
      · exact ⟨[],x,rfl,e⟩
      · exact ⟨y,z,t,e⟩
  intro x y e
  apply propext
  dsimp only
  rw [u x,u y,C.holds_selected h e]
  have b : C.read x=C.read y := by rw [←C.whole,←C.whole y,e]
  rw [h (x:=[]) rfl b]

end Capsule

def Bilateral (p : List A → List A → Y) := ∃ C : Capsule A, C.Answers p

namespace Bilateral
universe v w
variable {D : Sort v} {B : Sort w} {f : List A → List A → Y}

theorem left {f : List A → Y} (ok : Observable f) :
    Bilateral (fun x (_ : List A) => f x) := by
  obtain ⟨C,h⟩ := ok
  exact ⟨C,fun _ _ _ _ p _ => h p⟩

theorem right {f : List A → Y} (ok : Observable f) :
    Bilateral (fun (_ : List A) y => f y) := by
  obtain ⟨C,h⟩ := ok
  exact ⟨C,fun _ _ _ _ _ p => h p⟩

theorem joined {f : List A → Y} (ok : Observable f) :
    Bilateral (fun x y => f (x++y)) := by
  obtain ⟨C,h⟩ := ok
  refine ⟨C.capture,?_⟩
  intro x y z w p q
  rw [Capsule.capture_read,Capsule.capture_read] at p q
  exact h (by rw [C.read_append,C.read_append,p]; exact congrArg (C.act y) (congrFun q _))

theorem map (ok : Bilateral f) (k : Y → D) : Bilateral (fun x y => k (f x y)) := by
  obtain ⟨C,h⟩ := ok
  exact ⟨C,fun _ _ _ _ a b => congrArg k (h a b)⟩

theorem two {g : List A → List A → D} (ok : Bilateral f) (other : Bilateral g)
    (k : Y → D → B) : Bilateral (fun x y => k (f x y) (g x y)) := by
  obtain ⟨C,h⟩ := ok
  obtain ⟨E,e⟩ := other
  refine ⟨C.pair E,?_⟩
  intro x y z w a b
  rw [Capsule.pair_read,Capsule.pair_read] at a b
  dsimp only
  rw [h (congrArg Prod.fst a) (congrArg Prod.fst b),
    e (congrArg Prod.snd a) (congrArg Prod.snd b)]

theorem families {I : Type} (hi : Listed I) {f : List A → List A → I → Y}
    (ok : ∀ i, Bilateral (fun x y => f x y i)) : Bilateral f := by
  let C i := (ok i).choose
  refine ⟨Capsule.all hi C,?_⟩
  intro x y z w h k
  funext i
  apply (ok i).choose_spec
  · simpa only [Capsule.all_read] using congrFun h i
  · simpa only [Capsule.all_read] using congrFun k i

theorem selected {p : List A → List A → Prop} (h : Bilateral p) :
    Observable (Capsule.Selected p) := by
  obtain ⟨C,v⟩ := h
  exact ⟨_,C.holds_selected v⟩

theorem gap {p : List A → List A → Prop} (h : Bilateral p) :
    Observable (fun x => ∃ y z, x=y++z ∧ p y z) := by
  obtain ⟨C,v⟩ := h
  exact ⟨_,C.holds_any v⟩

end Bilateral
end
end GSH.Mixed.Cold
