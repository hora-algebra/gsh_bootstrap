module

public import GSH.Mixed.Sampled

@[expose] public section

/-!
Simultaneous marking. The output chunk at each letter can
depend on a deterministic state of the prefix, the current
letter, and any observation of the strict suffix.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section

structure Track (A B : Type) where
  Past : Type
  small : Listed Past
  start : Past
  reach : Past → A → Past
  right : Capsule A
  put : Past → A → right.State → List B

namespace Track
variable {A B : Type} (T : Track A B)

def run : List A → T.Past → List B
  | [],_ => []
  | a::x,l => T.put l a (T.right.read x) ++ run x (T.reach l a)

def output (x : List A) : List B := T.run x T.start

def lifted (C : Capsule B) : Capsule A where
  State := T.right.State × (T.Past → C.State)
  small := T.right.small.prod (arrows T.small C.small)
  nil := (T.right.nil,fun _ => C.nil)
  add a s := (T.right.add a s.1,fun l => C.act (T.put l a s.1) (s.2 (T.reach l a)))

theorem track_read (C : Capsule B) (x : List A) :
    (T.lifted C).read x=(T.right.read x, fun l => C.read (T.run x l)) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [Capsule.read_cons,ih]
    apply Prod.ext
    · rfl
    · funext l
      exact (C.read_append (T.put l a (T.right.read x)) (T.run x (T.reach l a))).symm

theorem finite : Passes T.output := by
  intro C
  refine ⟨T.lifted C,?_⟩
  intro x y e
  rw [track_read,track_read] at e
  exact congrFun (congrArg Prod.snd e) T.start

end Track

/-- A marked symbol is read on the decomposition left, letter,
right. The annotation may keep the letter, erase it, or issue a
bounded word of supplementary marks. -/
def traceAt {A B : Type} (i : List A → A → List A → List B) :
    List A → List A → List B
  | _,[] => []
  | p,a::t => i p a t ++ traceAt i (p++[a]) t

def trace {A B : Type} (i : List A → A → List A → List B) (x : List A) :=
  traceAt i [] x

namespace Passes
variable {A B : Type}

theorem tracked (C : Capsule A) (f : C.State → A → C.State → List B)
    (i : List A → A → List A → List B)
    (eq : ∀ p a t, f (C.read p) a (C.read t)=i p a t) :
    Passes (trace i) := by
  let T : Track A B := {
    Past := C.State → C.State
    small := C.functions
    start := id
    reach := fun s a => s ∘ C.add a
    right := C
    put := fun s a t => f (s C.nil) a t }
  have e (p x : List A) : T.run x (C.act p)=traceAt i p x := by
    induction x generalizing p with
    | nil => rfl
    | cons a x ih =>
      rw [Track.run,traceAt]
      have h : T.reach (C.act p) a=C.act (p++[a]) := by
        funext s
        exact (C.act_append p [a] s).symm
      rw [h,ih]
      exact congrArg (fun y => y++_) (eq p a x)
  have actual : T.output=trace i := funext fun x => e [] x
  rw [←actual]
  exact T.finite

theorem all_marks {i : List A → A → List A → List B}
    (test : Bilateral (fun x y a => i x a y)) : Passes (trace i) := by
  obtain ⟨C,h⟩ := test
  apply tracked C (fun p a t => i (C.applyTo p) a (C.applyTo t))
  intro p a t
  exact congrFun (Capsule.evaluate_pair h p t) a

theorem alphabet (ha : Listed A) {i : List A → A → List A → List B}
    (test : ∀ a, Bilateral (fun x y => i x a y)) : Passes (trace i) :=
  all_marks (Bilateral.families ha test)

theorem letter (g : A → B) : Passes (fun x => x.map g) := by
  have e : (fun x : List A => x.flatMap fun a => [g a])=(fun x => x.map g) := by
    funext x
    induction x with
    | nil => rfl
    | cons a x ih => simp only [List.flatMap_cons,List.map_cons,List.singleton_append]; rw [ih]
  rw [←e]
  exact single _

end Passes

namespace Observable
universe u
variable {A : Type} {U : Sort u} {p : List A → U}

theorem earlier (w : List A) (h : Observable p) : Observable (fun x => p (w++x)) := by
  obtain ⟨C,t⟩ := h
  exact ⟨C,fun _ _ e => t (by rw [C.read_append,C.read_append,e])⟩

theorem later (h : Observable p) (w : List A) : Observable (fun x => p (x++w)) := by
  obtain ⟨C,t⟩ := h
  refine ⟨C.capture,?_⟩
  intro x y e
  rw [Capsule.capture_read,Capsule.capture_read] at e
  exact t (by rw [C.read_append,C.read_append,e])

end Observable
end
end GSH.Mixed.Cold
