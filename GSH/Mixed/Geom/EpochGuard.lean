module

public import GSH.Mixed.Geom.LowReceipt

@[expose] public section

/-! Common protected continuations through the first hard from an
arbitrary common earlier epoch. The epoch need not begin before the
original word, and can include the output of a previous hard. -/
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

open GSH.Mix.Runs GSH.Recall GSH.Mixed.Cold
variable {u v u' v' : Tape α M D g.d} {cost center source : Nat}
  {W : Almanac T R s C L D}


namespace Protected

theorem zero (h : Protected R t u 0 n) (v : Tape α M D g.d) :
    Protected R (v++t) (v++u) (headAt v) n := by
  simpa only [Nat.add_zero] using h.prepend v

theorem first (h : Protected R t u 0 (Trial.reach g))
    (hard : W.Final) (room : inwardSpace s g C cost)
    (wf : WellFormed L (cutSeal (v++t)).1) (wf' : WellFormed L (cutSeal (v++u)).1) :
    ((cutSeal (v++t)).1=(cutSeal (v++u)).1 ∧ Through (cutSeal (v++t)).1) ∨
    Inward W (cutSeal (v++t)).1 (cutSeal (v++u)).1 (headAt v) cost :=
  (h.zero v).sealed hard room wf wf' (Nat.le_refl _)

theorem renew (h : Protected R t u a (Trial.reach g))
    (hard : W.Final) (room : inwardSpace s g C cost) (empty : seals v=0)
    (wf : WellFormed L (v++(cutSeal t).1)) (wf' : WellFormed L (v++(cutSeal u).1))
    (before : source≤headAt v+a) :
    (v++(cutSeal t).1=v++(cutSeal u).1 ∧ Through (v++(cutSeal t).1)) ∨
    Inward W (v++(cutSeal t).1) (v++(cutSeal u).1) source cost := by
  have old : WellFormed L (cutSeal (v++t)).1 := by rwa [clear empty]
  have new : WellFormed L (cutSeal (v++u)).1 := by rwa [clear empty]
  simpa only [clear empty] using (h.prepend v).sealed hard room old new before

theorem horizon (h : Protected R (v++t) (v++u) a (Trial.reach g))
    (early : headAt v≤a) (hard : W.Final) (room : inwardSpace s g C cost) (empty : seals v'=0)
    (wf : WellFormed L (v'++(cutSeal t).1)) (wf' : WellFormed L (v'++(cutSeal u).1))
    (before : source≤headAt v'+(a-headAt v)) :
    (v'++(cutSeal t).1=v'++(cutSeal u).1 ∧ Through (v'++(cutSeal t).1)) ∨
    Inward W (v'++(cutSeal t).1) (v'++(cutSeal u).1) source cost :=
  (h.strip early).renew hard room empty wf wf' before

end Protected
end
end GSH.Mixed.Geom
