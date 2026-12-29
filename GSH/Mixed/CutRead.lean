module

public import GSH.Mixed.TraceRank

@[expose] public section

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

open Journal

theorem Quad.exists {A I : Type} (h : Listed I)
    {f : I → List A → List A → List A → List A → Prop} (e : ∀ i, Quad (f i)) :
    Quad (fun a b c d => ∃ i, f i a b c d) := by
  let K i := (e i).choose
  refine ⟨Capsule.all h K,?_⟩
  intro a b c d x y z w a₁ a₂ a₃ a₄
  refine propext (exists_congr fun i => iff_of_eq ?_)
  apply (e i).choose_spec
  · simpa only [Capsule.all_read] using congrFun a₁ i
  · simpa only [Capsule.all_read] using congrFun a₂ i
  · simpa only [Capsule.all_read] using congrFun a₃ i
  · simpa only [Capsule.all_read] using congrFun a₄ i

theorem Arc.grown {X : Sort _} {f : Tape α M D d → Nat → Nat → X} (h : Arc f)
    (w : Journal α M D d) :
    Tri (fun a b c => f (Journal.erase (attach w (a++b++c))) (headAt w+headAt a)
      (headAt w+headAt (a++b))) := by
  apply (h.erase.onSuffix w).raw.congr
  intro a b c
  rw [cut,List.append_assoc a b c,cut]

theorem marks_regular (w : Journal α M D d) :
    Quad (fun a b c (_ : Tape α M D d) => Canonical a ∧ Canonical b ∧ Canonical c ∧
      headAt w<headAt w+headAt a ∧ headAt w+headAt a<headAt w+headAt (a++b)) := by
  have qa := (Tri.source (Canonical.regular (α:=α) (M:=M) (D:=D) (d:=d))).tail
  have qb := qa.rotate.rotate.rotate
  have qc := qa.rotate.rotate
  have qd := (Tri.combineRight (Span.earlierPoint w).initial.raw).tail
  apply (qa.two (qb.two (qc.two (qd.two (Span.earlierPoint w).raw.tail And) And) And) And).congr
  intro a b c y
  rw [start,cut,cut (x:=a++b),List.append_assoc a b (c++y),cut]

end
end GSH.Mixed.Cold
