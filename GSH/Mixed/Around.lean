module

public import GSH.Mixed.Almanac

@[expose] public section

/-!
All earlier and later single endpoints may be quantified.
Probe extends such point tests by false off the live tape.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M D : Type} {d : Nat}

theorem Bilateral.iff {A : Type} {p q : List A → List A → Prop}
    (h : Bilateral p) (e : ∀ x y, p x y ↔ q x y) :
    Bilateral q := by
  have eq : p=q := funext fun x => funext fun y => propext (e x y)
  rw [←eq];exact h

theorem Arc.before {q : Tape α M D d → Nat → Nat → Prop} (h : Arc q) :
    Marked (fun t j => ∃ i, i≤j ∧ q t i j) := by
  apply h.marks.project.iff
  intro x y
  constructor
  · rintro ⟨u,v,rfl,e⟩
    exact ⟨_,by rw [head_advance];omega,e⟩
  · rintro ⟨i,b,e⟩
    obtain ⟨u,v,rfl,rfl⟩ := split_letters _ _ b
    exact ⟨_,_,rfl,e⟩

theorem Arc.after {q : Tape α M D d → Nat → Nat → Prop} (h : Arc q) :
    Marked (fun t i => ∃ j, i≤j ∧ j≤headAt t ∧ q t i j) := by
  apply h.marks.projectLater.iff
  intro x y
  constructor
  · rintro ⟨u,v,rfl,e⟩
    rw [←List.append_assoc]
    exact ⟨_,by rw [head_advance];omega,by rw [head_advance (x++u)];omega,e⟩
  · rintro ⟨j,b,k,e⟩
    rw [head_advance] at k
    obtain ⟨u,v,rfl,l⟩ := split_letters y (j-headAt x) (by omega)
    have : headAt (x++u)=j := by rw [head_advance];omega
    exact ⟨_,_,rfl,by rw [List.append_assoc,this];exact e⟩

variable {p : Tape α M D d → Nat → Prop}

theorem Marked.probe (h : Marked p) :
    Probe (fun t i => i≤headAt t ∧ p t i) := by
  apply (Probe.gap h.raw).iff
  intro t n
  constructor
  · rintro ⟨x,y,rfl,w,e⟩
    have : headAt x=n := Int.ofNat_inj.mp w
    rw [←this]
    exact ⟨by rw [head_advance];omega,e⟩
  · rintro ⟨b,e⟩
    obtain ⟨x,y,rfl,rfl⟩ := split_letters _ _ b
    exact ⟨_,_,rfl,rfl,e⟩

theorem Marked.bounded (h : Marked p)
    (b : ∀ t i, p t i → i≤headAt t) : Probe p :=
  h.probe.iff (fun t i => ⟨And.right,fun e => ⟨b t i e,e⟩⟩)

theorem Marked.past (h : Marked p) :
    Marked (fun t j => ∃ i, i≤j ∧ p t i) := h.left.before

theorem Marked.exists_of {I : Type} {q : Tape α M D d → Nat → I → Prop}
    (vals : Listed I) (h : ∀ i, Marked (fun t n => q t n i)) :
    Marked (fun t n => ∃ i, q t n i) :=
  (Bilateral.families vals (f:=fun x y i => q (x++y) (headAt x) i)
    (fun i => (h i).raw)).map (fun p => ∃ i, p i)

end
end GSH.Mixed.Cold

