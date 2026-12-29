module

public import GSH.Mixed.Journal

@[expose] public section

/-!
Algebra of substitutions on independently marked sections.
The same geometric probes are available on paid histories
and on unmarked continuations.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

universe u
variable {X : Sort u} {A B : Type} {f g' h k : List B → List A}

theorem Bilateral.via₂ {p : List A → List A → X}
    (w : Bilateral p) (a : Passes f) (b : Passes g') :
    Bilateral (fun x y => p (f x) (g' y)) := by
  obtain ⟨C,s⟩ := w
  obtain ⟨D,t⟩ := (Bilateral.left (a C)).two (Bilateral.right (b C)) Prod.mk
  refine ⟨D,?_⟩
  intro x y z w i j
  have e := Prod.mk.inj (t i j)
  exact s e.1 e.2

theorem Tri.via₃ {p : List A → List A → List A → X}
    (w : Tri p) (a : Passes f) (b : Passes g') (c : Passes h) :
    Tri (fun x y z => p (f x) (g' y) (h z)) := by
  obtain ⟨C,s⟩ := w
  apply ((Tri.source (a C)).two ((Tri.central (b C)).two (Tri.target (c C)) Prod.mk)
    Prod.mk).by_equal
  intro x y z x' y' z' e
  obtain ⟨d,t⟩ := Prod.mk.inj e
  obtain ⟨e,f⟩ := Prod.mk.inj t
  exact s d e f

theorem Marked.erase {p : Tape α M D d → Nat → X} (h : Marked p) :
    Marked (fun t i => p (Journal.erase t) i) := by
  unfold Marked
  simp only [Journal.erase_add]
  simpa only [Journal.erase_head] using h.raw.via₂ Journal.forgotten Journal.forgotten

theorem Arc.erase {p : Tape α M D d → Nat → Nat → X} (h : Arc p) :
    Arc (fun t i j => p (Journal.erase t) i j) := by
  apply (h.marks.via₃ Journal.forgotten Journal.forgotten Journal.forgotten).congr
  intro x y z
  simp only [Journal.erase_add,head_advance,Journal.erase_head]

theorem Arc.initial {p : Tape α M D d → Nat → Nat → X} (h : Arc p) :
    Marked (fun t i => p t 0 i) := by
  obtain ⟨C,v⟩ := h
  refine ⟨C,?_⟩
  intro a b c d x y
  exact v (a:=[]) (x:=[]) rfl x y

theorem Arc.finalAt {p : Tape α M D d → Nat → Nat → X} (h : Arc p) :
    Marked (fun t i => p t i (headAt t)) := by
  obtain ⟨C,v⟩ := h
  refine ⟨C,?_⟩
  intro a b c d x y
  simpa only [List.append_nil] using (v (c:=[]) (z:=[]) x y rfl)

end
end GSH.Mixed.Cold
