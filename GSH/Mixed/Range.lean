module

public import GSH.Mixed.Dual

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
variable {I : Type}

def Reachable (f : Tape α M D d → Nat → Nat → I) (x : I) :=
  ∃ t i j, i≤j ∧ j≤headAt t ∧ f t i j=x

theorem Arc.reachable {f : Tape α M D d → Nat → Nat → I} (h : Arc f) :
    Listed {x : I // Reachable f x} := by
  obtain ⟨C,r⟩ := h
  let H (x : I) a b c := f (a++b++c) (headAt a) (headAt (a++b))=x
  have can (x : {x // Reachable f x}) : ∃ a b c, H x.val a b c := by
    obtain ⟨t,i,j,l,m,e⟩ := x.property
    obtain ⟨a,b,c,rfl,rfl,rfl⟩ := Arc.split l m
    exact ⟨a,b,c,e⟩
  apply GSH.Stages.listed_inj (C.small.prod (C.small.prod C.small))
    (fun x => (C.read (can x).choose,C.read (can x).choose_spec.choose,
      C.read (can x).choose_spec.choose_spec.choose))
  intro x y e
  obtain ⟨e₁,e'⟩ := Prod.mk.inj e
  obtain ⟨e₂,e₃⟩ := Prod.mk.inj e'
  exact Subtype.ext ((can x).choose_spec.choose_spec.choose_spec.symm.trans
    ((r e₁ e₂ e₃).trans (can y).choose_spec.choose_spec.choose_spec))


variable {w v : Journal α M D d} {t : Tape α M D d}
universe u
variable {X : Sort u}

theorem PairRead.atCuts {f : Journal α M D d → Nat → Nat → X} (h : PairRead f w v)
    (t : Tape α M D d) (e : i≤j) :
    f (attach w t) (point w t i) (point w t j)=
    f (attach v t) (point v t i) (point v t j) :=
  h (gap.ordered t e) (gap.valid t j)

theorem SingleRead.atCut {f : Journal α M D d → Nat → X} (h : SingleRead f w v)
    (t : Tape α M D d) (i : Nat) :
    f (attach w t) (point w t i)=f (attach v t) (point v t i) :=
  h (gap.valid t i)

theorem SingleRead.whole {f : Journal α M D d → Nat → X} (h : SingleRead f w v)
    (t : Tape α M D d) :
    f (attach w t) (headAt (attach w t))=f (attach v t) (headAt (attach v t)) := by
  rw [length_at,length_at];exact h (Nat.le_refl _)

theorem SingleRead.base {f : Journal α M D d → Nat → X} (h : SingleRead f w v)
    (t : Tape α M D d) :
    f (attach w t) (headAt w)=f (attach v t) (headAt v) := by
  simpa only [start] using h.atCut t 0

end
end GSH.Mixed.Cold

