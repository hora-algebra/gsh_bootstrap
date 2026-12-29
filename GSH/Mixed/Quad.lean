module

public import GSH.Mixed.Many

@[expose] public section

/-!
Project a fourth mark from any of the three consecutive
pieces of the tape. The additional mark can denote an older
row or a later column of an independent pilot.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Quad
open scoped Classical
noncomputable section
universe u v w

variable {A : Type} {R : Sort u} {S : Sort v} {U : Sort w}
variable {f : List A → List A → List A → List A → R}

theorem map (h : Quad f) (k : R → U) : Quad (fun x y z w => k (f x y z w)) := by
  obtain ⟨C,t⟩ := h
  exact ⟨C,fun _ _ _ _ _ _ _ _ a b c d => congrArg k (t a b c d)⟩

theorem two {g : List A → List A → List A → List A → S} (a : Quad f) (b : Quad g)
    (k : R → S → U) : Quad (fun x y z w => k (f x y z w) (g x y z w)) := by
  obtain ⟨C,t⟩ := a
  obtain ⟨D,s⟩ := b
  refine ⟨C.pair D,?_⟩
  intro i j m n x y z w e p q r
  rw [Capsule.pair_read,Capsule.pair_read] at e p q r
  dsimp only
  rw [t (congrArg Prod.fst e) (congrArg Prod.fst p) (congrArg Prod.fst q) (congrArg Prod.fst r),
      s (congrArg Prod.snd e) (congrArg Prod.snd p) (congrArg Prod.snd q) (congrArg Prod.snd r)]

theorem rotate (h : Quad f) : Quad (fun x y z w => f w x y z) := by
  obtain ⟨C,t⟩ := h
  exact ⟨C,fun _ _ _ _ _ _ _ _ a b c d => t d a b c⟩

variable {p : List A → List A → List A → List A → Prop}

theorem left (ok : Quad p) :
    Tri (fun x y z => ∃ a b, x=a++b ∧ p a b y z) := by
  obtain ⟨C,h⟩ := ok
  refine ⟨C.cuts,?_⟩
  intro x y z u v w e g k
  have mv {x y z u v w : List A} (e : C.cuts.read x=C.cuts.read u)
      (g : C.cuts.read y=C.cuts.read v) (k : C.cuts.read z=C.cuts.read w)
      (m : ∃ a b, x=a++b ∧ p a b y z) :
      ∃ a b, u=a++b ∧ p a b v w := by
    obtain ⟨a,b,t,l⟩ := m
    obtain ⟨i,j,o,r,s⟩ := Capsule.relocate e t
    exact ⟨i,j,o,h r s (Capsule.unmark g) (Capsule.unmark k) ▸ l⟩
  exact propext ⟨mv e g k,mv e.symm g.symm k.symm⟩

theorem middle (ok : Quad p) :
    Tri (fun x y z => ∃ a b, y=a++b ∧ p x a b z) :=
  ok.rotate.left.rotate.rotate

theorem right (ok : Quad p) :
    Tri (fun x y z => ∃ a b, z=a++b ∧ p x y a b) :=
  ok.rotate.rotate.left.rotate

end
end GSH.Mixed.Cold.Quad
