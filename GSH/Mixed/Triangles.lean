module

public import GSH.Mixed.Measure

@[expose] public section

/-!
Ordered observations supported by two integer marks. Relations
can be composed through arbitrary intermediate marks. Movement
across empty tape symbols costs no integer positions.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section
universe u v w
variable {A : Type} {X : Sort u} {Y : Sort v} {Z : Sort w}

namespace Tri
variable {f : List A → List A → List A → X}

theorem by_equal {g : List A → List A → List A → Y} (h : Tri f)
    (k : ∀ a b c x y z, f a b c=f x y z → g a b c=g x y z) : Tri g := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun _ _ _ _ _ _ e d j => k _ _ _ _ _ _ (h e d j)⟩

theorem congr {g : List A → List A → List A → X}
    (h : Tri f) (e : ∀ a b c, f a b c=g a b c) : Tri g :=
  h.by_equal (fun a b c x y z h => (e a b c).symm.trans (h.trans (e x y z)))

theorem head (h : Tri f) : Quad (fun x y z w => f (x++y) z w) := by
  obtain ⟨C,u⟩ := h
  refine ⟨C.capture,?_⟩
  intro x y z w a b c d e r s t
  simp only [Capsule.capture_read] at e r s t
  exact u (by rw [C.read_append,C.read_append,e]; exact congrArg _ (congrFun r _))
    (congrFun s _) (congrFun t _)

theorem tail (h : Tri f) : Quad (fun x y z w => f x y (z++w)) :=
  h.rotate.rotate.head.rotate.rotate

theorem interior (h : Tri f) : Quad (fun x y z w => f x (y++z) w) :=
  h.rotate.head.rotate.rotate.rotate

theorem unpair (h : Tri f) : Bilateral (fun x y => f x [] y) := by
  obtain ⟨C,v⟩ := h
  exact ⟨C, fun _ _ _ _ a b => v a rfl b⟩

theorem ignoreFirst {r : List A → List A → X} (h : Bilateral r) :
    Tri (fun (_ : List A) x y => r x y) :=
  (ignoreLast h).rotate.rotate

theorem source {r : List A → X} (h : Observable r) :
    Tri (fun x (_ _ : List A) => r x) :=
  ignoreLast (Bilateral.left h)

theorem central {r : List A → X} (h : Observable r) :
    Tri (fun (_ : List A) y (_ : List A) => r y) :=
  ignoreLast (Bilateral.right h)

theorem target {r : List A → X} (h : Observable r) :
    Tri (fun (_ _ : List A) z => r z) :=
  ignoreFirst (Bilateral.right h)

end Tri

variable {α M D : Type} {d : Nat}

theorem head_advance (x y : Tape α M D d) :
    Tape.headAt (x++y)=Tape.headAt x+Tape.headAt y := by
  simp [Tape.headAt]

theorem split_letters (t : Tape α M D d) (i : Nat) (le : i≤Tape.headAt t) :
    ∃ x y, t=x++y ∧ Tape.headAt x=i := by
  induction t generalizing i with
  | nil => exact ⟨[],[],rfl,Nat.eq_zero_of_le_zero le |>.symm⟩
  | cons a t ih =>
    by_cases z : i=0
    · exact ⟨[],_,rfl,z.symm⟩
    have h := head_advance [a] t
    have n : Tape.headAt [a] ≤ 1 := by cases a <;> simp [Tape.headAt,Tape.letters,List.filterMap_cons,Symbol.literal]

    change i≤Tape.headAt ([a]++t) at le
    obtain ⟨x,y,e,pos⟩ := ih (i-Tape.headAt [a]) (by omega)
    refine ⟨[a]++x,y,by rw [e,List.append_assoc];rfl,?_⟩
    rw [head_advance,pos]
    omega

end
end GSH.Mixed.Cold
