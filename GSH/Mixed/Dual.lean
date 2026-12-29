module

public import GSH.Mixed.Press

@[expose] public section

/-!
Regular equality conditions on two earlier words. The capsule
remembers a complete transformation, so that the same property
holds after appending any common segment. Tests of future marks
are taken on a common continuation and both pasts are kept fixed.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Mixed.PacketSpec
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r m n δ : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}
    {p : Param} {P Q : Line} {a : Rank p}
    {good : Tape α M D d → Prop} {Y : Tape α M D d → Line}

universe u
variable {A I : Type} {X : Sort u}

def Recallable (R : List A → List A → Prop) :=
  ∃ B : Capsule A, ∀ ⦃x y⦄, B.read x=B.read y → R x y

namespace Recallable
variable {R S : List A → List A → Prop}

theorem of_view (Q : Capsule A) : Recallable Q.View :=
  ⟨Q.capture, fun _ _ e => by simpa only [Capsule.capture_read] using! e⟩

theorem keep (h : Recallable R) : Recallable (fun x y => ∀ z, R (x++z) (y++z)) := by
  obtain ⟨C,e⟩ := h
  refine ⟨C.capture,?_⟩
  intro a b eq z
  simp only [Capsule.capture_read] at eq
  apply e
  rw [C.read_append,C.read_append,eq]

theorem strengthen (h : Recallable R) (u : ∀ ⦃x y⦄, R x y → S x y) : Recallable S := by
  obtain ⟨C,e⟩ := h
  exact ⟨C,fun _ _ k => u (e k)⟩

theorem and (h : Recallable R) (k : Recallable S) :
    Recallable (fun x y => R x y ∧ S x y) := by
  obtain ⟨C,e⟩ := h
  obtain ⟨D,v⟩ := k
  refine ⟨C.pair D,?_⟩
  intro x y u
  rw [Capsule.pair_read,Capsule.pair_read] at u
  exact ⟨e (Prod.mk.inj u).1,v (Prod.mk.inj u).2⟩

theorem forAll (hl : Listed I) {Z : I → List A → List A → Prop}
    (h : ∀ i, Recallable (Z i)) :
    Recallable (fun x y => ∀ i, Z i x y) := by
  let Q i := (h i).choose
  refine ⟨Capsule.all hl Q,?_⟩
  intro x y e i
  apply (h i).choose_spec
  simpa only [Capsule.all_read] using congrFun e i

theorem hold {f : List A → X} (h : Observable f) :
    Recallable (fun x y => f x=f y) := h

end Recallable

open Journal
def PairRead (f : Journal α M D d → Nat → Nat → X) (w v : Journal α M D d) :=
  ∀ ⦃t i j⦄, i≤j → j≤headAt t →
    f (attach w t) (headAt w+i) (headAt w+j) =
      f (attach v t) (headAt v+i) (headAt v+j)

def SingleRead (f : Journal α M D d → Nat → X) (w v : Journal α M D d) :=
  ∀ ⦃t i⦄, i≤headAt t →
    f (attach w t) (headAt w+i) = f (attach v t) (headAt v+i)

theorem Arc.recall {f : Journal α M D d → Nat → Nat → X} (h : Arc f) :
    Recallable (PairRead f) := by
  obtain ⟨B,e⟩ := h
  apply (Recallable.of_view B).strengthen
  intro w v u t i j ij jt
  obtain ⟨a,b,c,rfl,rfl,rfl⟩ := Arc.split ij jt
  have k : B.read (w++Journal.plain a)=B.read (v++Journal.plain a) := by
    rw [B.read_append,B.read_append,u]
  have r := e k (rfl : B.read (Journal.plain b)=_) (rfl : B.read (Journal.plain c)=_)
  simpa only [attach,plain_add,head_advance,plain_head,Nat.add_assoc,List.append_assoc] using r

theorem Marked.recall {f : Journal α M D d → Nat → X} (h : Marked f) :
    Recallable (SingleRead f) := by
  apply h.left.recall.strengthen
  exact fun _ _ k _ _ t => k (Nat.le_refl _) t

end
end GSH.Mixed.Cold

