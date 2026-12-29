module

public import GSH.Mixed.Geom.BankSplit

@[expose] public section

/-! Recover the ordered strict prehistory of a selected
visible panel in either presentation. -/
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


structure Opposite (K : Control R) (w w' : Word α) (a b : Nat) : Prop where
  slide : Slide R w w' a b
  left : Bank K w a
  right : Bank K w' b

namespace Opposite
variable (h : Opposite K w w' a b)
include h

theorem symm : Opposite K w' w b a := ⟨h.slide.symm,h.right,h.left⟩

theorem earlier (firm : Firm K w w' a b U.run U'.run)
    (left : U.At y l r) (right : U'.At y' l' r') :
    Relax g a b U.prior U'.prior := by
  have first := K.runs_sorted w
  have second := K.runs_sorted w'
  rw [left.split] at first
  rw [right.split] at second
  have old := (List.pairwise_append.mp first).1
  have prior := (List.pairwise_append.mp second).1
  obtain ⟨l₁,m₁,s₁⟩ := BankSplit.exists_split a old
  obtain ⟨l₂,m₂,s₂⟩ := BankSplit.exists_split b prior
  have batch : Batch K w w' a b m₁ m₂ := by
    have := firm.pair.left
    apply Batch.sorted (s₁.right old) (s₂.right prior)
    · intro F v
      obtain ⟨yes,early,lo⟩ := (s₁.suffix left.split).mp v
      obtain ⟨G,pair,good,late⟩ := h.slide.moves yes lo
      exact ⟨G,(s₂.suffix right.split).mpr ⟨good,by have := pair.left;omega,late⟩,
        h.slide,pair,yes,lo⟩
    intro G v
    obtain ⟨good,early,lo⟩ := (s₂.suffix right.split).mp v
    obtain ⟨F,pair,yes,late⟩ := h.slide.symm.moves good lo
    exact ⟨F,(s₁.suffix left.split).mpr ⟨yes,by have := pair.left;omega,late⟩,
      h.slide,pair.symm,yes,late⟩
  rw [left.fromPrior,right.fromPrior,s₁.append,s₂.append,Control.next_append,Control.next_append]
  exact batch.balance h.left (.inr ⟨s₁.first h.left left.before
    (fun _ v => (Control.earlier_iff left.split|>.mp v).1),
    s₂.first h.right right.before (fun _ v => (Control.earlier_iff right.split|>.mp v).1)⟩)

theorem result (firm : Firm K w w' a b U.run U'.run)
    (left : U.Actual y) (right : U'.Actual y') :
    U.date+b=U'.date+a ∧ U.erased=U'.erased := by
  obtain ⟨_,_,l⟩ := left
  obtain ⟨_,_,r⟩ := right
  obtain ⟨past,del⟩ := firm.restored h.left (h.earlier firm l r)
  exact ⟨past.out,del⟩

theorem rest (firm : Firm K w w' a b U.run U'.run)
    (left : U.Actual y) (right : U'.Actual y')
    (values : Copies K w w' a b y y') : U.rest=U'.rest := by
  obtain ⟨_,_,l⟩ := left
  obtain ⟨_,_,r⟩ := right
  exact l.agree_rest r firm values (firm.restored h.left (h.earlier firm l r)).1

end Opposite
end
end GSH.Mixed.Geom
