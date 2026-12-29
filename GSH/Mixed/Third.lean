module

public import GSH.Mixed.BaseProbe

@[expose] public section

/-!
Inserting an extra split on either side of a queried gap.
The order of the cases is important for a stamp, a run
of empty frames, or an inquiry made just before a letter.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

universe u
variable {A : Type} {R : Sort u}
namespace Tri
variable {f : List A → List A → R}
variable {p : List A → List A → List A → Prop}

theorem combineLeft (h : Bilateral f) : Tri (fun a b c => f (a++b) c) := by
  obtain ⟨C,s⟩ := h
  refine ⟨C.capture,?_⟩
  intro x y z a b c e f g
  rw [Capsule.capture_read,Capsule.capture_read] at e f g
  exact s (by rw [C.read_append,C.read_append,e];exact congrArg _ (congrFun f _)) (congrFun g _)

theorem combineRight (h : Bilateral f) : Tri (fun a b c => f a (b++c)) := by
  obtain ⟨C,s⟩ := h
  refine ⟨C.capture,?_⟩
  intro x y z a b c e f g
  rw [Capsule.capture_read,Capsule.capture_read] at e f g
  exact s (congrFun e _) (by rw [C.read_append,C.read_append,f];exact congrArg _ (congrFun g _))

theorem ignoreLast (h : Bilateral f) :
    Tri (fun a b (_ : List A) => f a b) := by
  obtain ⟨C,s⟩ := h
  exact ⟨C,fun _ _ _ _ _ _ a b _ => s a b⟩

theorem projectLater (h : Tri p) :
    Bilateral (fun x y => ∃ b c, y=b++c ∧ p x b c) := by
  obtain ⟨C,s⟩ := h.rotate.project
  exact ⟨C,fun _ _ _ _ a b => s b a⟩

end Tri

variable {α M D : Type} {d : Nat}
namespace Bilateral

theorem forward_test (j : Int) :
    Bilateral (fun a b : Tape α M D d =>
      Tape.width (a++b)=((Tape.width a+j).toNat:Int)) := by
  have h (a b : Tape α M D d) :
      Tape.width (a++b)=((Tape.width a+j).toNat:Int) ↔
        (Tape.width b=j ∨ Tape.width a=0 ∧ Tape.width b=0 ∧ j<0) := by
    have := Tape.nonneg a
    have := Tape.nonneg b
    rw [Tape.width_append]; omega
  have right : Observable (fun b : Tape α M D d => Tape.width b=j) := by
    apply (Observable.gap_cap (j.toNat+1)).by_equal
    intro a b e
    apply propext
    unfold Tape.width
    omega
  simp only [h]
  have eq : Observable (fun a : Tape α M D d => Tape.width a=0) :=
    (Observable.width_low 1).iff (fun a => by have := Tape.nonneg a;omega)
  exact (Bilateral.right right).two ((Bilateral.left eq).two (Bilateral.right eq)
    (fun x y => x ∧ y ∧ j<0)) Or

theorem back_test (j : Int) :
    Bilateral (fun a b : Tape α M D d =>
      Tape.width a=((Tape.width (a++b)+j).toNat:Int)) := by
  have eq : Observable (fun a : Tape α M D d => Tape.width a=0) :=
    (Observable.width_low 1).iff (fun a => by have := Tape.nonneg a;omega)
  apply (Bilateral.left eq |>.two
    (Bilateral.right (Observable.gap_cap ((-j).toNat+1))) Prod.mk).by_equal
  intro x y a b e
  simp only [Prod.mk.injEq] at e
  have h := Iff.of_eq e.1
  apply propext
  simp only [Tape.width,Tape.letters_append,List.length_append] at *
  omega

end Bilateral

end
end GSH.Mixed.Cold
