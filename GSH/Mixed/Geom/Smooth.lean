module

public import GSH.Mixed.Geom.BalanceEdges
public import GSH.Mixed.Geom.BoundaryPast

@[expose] public section

/-! Agreement through the common completed segment and a
possible unresolved header. Only that final region is allowed
to differ in the presence of administrative symbols. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

namespace Tape
variable {v u p₀ q₀ : Tape α M D d} {h : Nat} {a₀ : α}

structure Calm (d h x : Nat) (v : Tape α M D d) : Prop where
  length : x≤h+headAt v
  clear : ∀ i, h+i<x → ¬Touches v i
  exits : ∀ {b k j y r}, Finished v b k j y r →
    (x:Int) ≤ h+b+4*d ∧ (k ≠ .passive → (x:Int) ≤ h+b)

theorem Calm.early (v : Tape α M D d) (lt : x≤h) : Calm d h x v := by
  refine ⟨by omega,fun _ lo => by omega,?_⟩
  intro _ _ _ _ _ fin
  have := fin.bounds
  omega

theorem Calm.plain (w : Word α) (lo : x≤h+w.length) :
    Calm d h x (Tape.plain w : Tape α M D d) := by
  refine ⟨by simpa only [headAt,letters_plain],fun _ _ => touches_plain _ _,?_⟩
  intro _ _ _ _ _ fin
  exact (NoExit.plain _ fin).elim

def Smooth (a₀ : α) (t u : Tape α M D d) (x : Nat) : Prop :=
  ∃ l v w : Tape α M D d, t=l++v ∧ u=l++w ∧ Calm d (headAt l) x v ∧
    Calm d (headAt l) x w ∧ ∀ i : Nat, headAt l≤i → i<x →
      line a₀ (letters t) i=line a₀ (letters u) i

theorem SamePast.smooth (e : SamePast v u x) (a₀ : α) : Smooth a₀ v u x := by
  obtain ⟨l,v,u,rfl,rfl,h⟩ := e
  change x≤headAt l at h
  exact ⟨l,v,u,rfl,rfl,.early _ h,.early _ h,fun _ _ _ => by omega⟩

theorem Calm.shorten (c : Calm d h x v) (le : z≤x) : Calm d h z v := by
  have := c.length
  refine ⟨by omega,fun i lo => c.clear _ (by omega),?_⟩
  intro _ _ _ _ _ fin
  obtain ⟨_,active⟩ := c.exits fin
  exact ⟨by omega,fun h => by have := active h;omega⟩

namespace Smooth
variable (prf : Smooth a₀ v u x)
include prf

theorem symm : Smooth a₀ u v x := by
  obtain ⟨l,v,u,rfl,rfl,a,b,read⟩ := prf
  exact ⟨l,u,v,rfl,rfl,b,a,fun _ lo hi => (read _ lo hi).symm⟩

theorem shorter (le : z≤x) : Smooth a₀ v u z := by
  obtain ⟨l,v,u,rfl,rfl,a,b,read⟩ := prf
  exact ⟨l,v,u,rfl,rfl,a.shorten le,b.shorten le,fun _ lo _ => read _ lo (by omega)⟩

theorem lengths : x ≤ (letters v).length ∧ x ≤ (letters u).length := by
  obtain ⟨l,v,u,rfl,rfl,a,b,_⟩ := prf
  simpa only [headAt,letters_append,List.length_append] using And.intro a.length b.length

end Smooth
end Tape
end
end GSH.Mixed.Geom
