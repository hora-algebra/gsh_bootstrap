module

public import GSH.Mixed.Geom.FirmStep

@[expose] public section

/-! Ordered matching of strict future supports. No
alignment of partial supports at the left boundary is
assumed. -/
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

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}


inductive Batch (K : Control R) (w w' : Word α) (a b : Nat) :
    List (Run α) → List (Run α) → Prop where
  | nil : Batch K w w' a b [] []
  | cons {F G : Run α} {l r : List (Run α)} : Firm K w w' a b F G →
      Batch K w w' a b l r → Batch K w w' a b (F::l) (G::r)

namespace Batch

theorem sorted (left : l.Pairwise Run.Before) (right : r.Pairwise Run.Before)
    (east : ∀ F∈l, ∃ G∈r, Firm K w w' a b F G)
    (west : ∀ G∈r, ∃ F∈l, Firm K w w' a b F G) :
    Batch K w w' a b l r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact .nil
    | cons G r => obtain ⟨_,h,_⟩ := west G List.mem_cons_self;contradiction
  | cons F l ih =>
    cases r with
    | nil => obtain ⟨_,h,_⟩ := east F List.mem_cons_self;contradiction
    | cons G r =>
      obtain ⟨early,ls⟩ := List.pairwise_cons.mp left
      obtain ⟨late,rs⟩ := List.pairwise_cons.mp right
      have head : Firm K w w' a b F G := by
        obtain ⟨H,mem,h⟩ := east F List.mem_cons_self
        obtain ⟨I,part,i⟩ := west G List.mem_cons_self
        rcases List.mem_cons.mp mem with rfl|e
        · exact h
        rcases List.mem_cons.mp part with rfl|f
        · exact i
        have := h.pair.left
        have := i.pair.left
        have : G.lo<H.lo := late _ e
        have : F.lo<I.lo := early _ f
        omega
      have := head.pair.left
      refine .cons head (ih ls rs ?_ ?_)
      · intro I e
        obtain ⟨H,mem,h⟩ := east I (List.mem_cons_of_mem _ e)
        refine ⟨H,(List.mem_cons.mp mem).resolve_left ?_,h⟩
        rintro rfl
        have := h.pair.left
        have : F.lo<I.lo := early _ e
        omega
      intro H e
      obtain ⟨I,mem,i⟩ := west H (List.mem_cons_of_mem _ e)
      refine ⟨I,(List.mem_cons.mp mem).resolve_left ?_,i⟩
      rintro rfl
      have := i.pair.left
      have : G.lo<H.lo := late _ e
      omega

theorem guide (u : Slide R w w' a b) (left : l.Pairwise Run.Before)
    (right : r.Pairwise Run.Before)
    (all : ∀ F, F∈l ↔ (F : Run α).Yes R w (2*K.pre) ∧ a+i<F.lo)
    (other : ∀ G, G∈r ↔ (G : Run α).Yes R w' (2*K.pre) ∧ b+i<G.lo) :
    Batch K w w' a b l r := by
  apply sorted left right
  · intro F here
    obtain ⟨yes,near⟩ := (all F).mp here
    obtain ⟨G,pair,ok,_⟩ := u.moves yes (by omega)
    exact ⟨G,(other G).mpr ⟨ok,by have := pair.left;omega⟩,u,pair,yes,by omega⟩
  intro G there
  obtain ⟨yes,near⟩ := (other G).mp there
  obtain ⟨F,pair,ok,_⟩ := u.symm.moves yes (by omega)
  have := pair.left
  exact ⟨F,(all F).mpr ⟨ok,by omega⟩,u,pair.symm,ok,by omega⟩

end Batch
end
end GSH.Mixed.Geom
