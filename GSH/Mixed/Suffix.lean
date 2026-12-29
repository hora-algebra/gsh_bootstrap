module

public import GSH.Mixed.Positions

@[expose] public section

/-!
Any marked test of the symbolic history can be lifted to a
symbol cut of the unused suffix. The read is uniform in past
journal entries. The new cuts in the continuation are never
forced into the interior of the preceding history.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
universe u v w
variable {A : Type} {X : Sort u} {Y : Sort v} {Z : Sort w}


variable {α M D : Type} {d : Nat}

theorem Passes.prepend (a : List A) : Passes (fun x => a++x) := by
  intro C
  exact ⟨C,fun x y h => by dsimp only;rw [C.read_append,C.read_append,h]⟩

theorem Journal.grow (w : Journal α M D d) : Passes (attach w) := by
  intro C
  exact ((Passes.prepend w) C).via Journal.clear

theorem Marked.onSuffix {f : Journal α M D d → Nat → X}
    (h : Marked f) (w : Journal α M D d) :
    Pos (fun t i => f (Journal.attach w t) (Journal.point w t i)) := by
  apply (h.raw.via₂ (Journal.grow w) Journal.clear).by_equal
  intro x y a b e
  simpa only [Journal.cut,head_advance,Journal.plain_head,Journal.attach,Journal.plain_add,List.append_assoc]
    using e

theorem Arc.onSuffix {f : Journal α M D d → Nat → Nat → X}
    (h : Arc f) (w : Journal α M D d) :
    Span (fun t i j => f (Journal.attach w t) (Journal.point w t i) (Journal.point w t j)) := by
  apply (h.marks.via₃ (Journal.grow w) Journal.clear Journal.clear).congr
  intro x y z
  dsimp only
  rw [Journal.cut,List.append_assoc x y z,Journal.cut]
  simp only [Journal.attach,Journal.plain_add,head_advance,Journal.plain_head,List.append_assoc]

theorem FirstGap.regular : Pos (FirstGap (α:=α) (M:=M) (D:=D) (d:=d)) := by
  apply (Bilateral.left Canonical.regular).by_equal
  intro a b c d e
  simpa only [FirstGap.split] using e

theorem Span.samePoint (w : Journal α M D d) :
    Span (fun t i j => Journal.point w t i=Journal.point w t j) :=
  ((Arc.cap 1).onSuffix w).map (·=0) |>.iff (fun t i j e _ => by
    have := Journal.point_order w t e
    omega)

theorem Span.earlierPoint (w : Journal α M D d) :
    Span (fun t i j => Journal.point w t i<Journal.point w t j) :=
  Arc.positive.onSuffix w

end
end GSH.Mixed.Cold
