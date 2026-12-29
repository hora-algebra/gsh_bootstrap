module

public import GSH.Mixed.Geom.Batch

@[expose] public section

/-! Any payload invariant on translated strict supports
produces exactly the same continuation after the first
such output. -/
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


def Copies (K : Control R) (w w' : Word α) (a b : Nat)
    (y y' : Run α → Prior → D) :=
  ∀ F G, Firm K w w' a b F G → ∀ p p', y F p=y' G p'

theorem Copies.symm (h : Copies K w w' a b y y') : Copies K w' w b a y' y :=
  fun F G pair p p' => (h G F pair.symm p' p).symm

theorem Batch.text (h : Batch K w w' a b l r) (u : Slide R w w' a b)
    (values : Copies K w w' a b y y') (past : Previous a b p p')
    (valid : K.Valid w p l) (early : a≤p.out) (T : Action α M V) :
    K.interval w T y p l w.length=K.interval w' T y' p' r w'.length := by
  induction h generalizing p p' with
  | nil =>
    simp only [Control.interval,Control.stream,Control.next,List.nil_append,
      u.raw early u.first past.out u.extent]
  | @cons F G l r h k ih =>
    have late : a≤(F.after K w p).out := by
      change a≤F.output K w p
      have := valid.ready.early
      omega
    rw [Control.interval_cons,Control.interval_cons,
      h.step past early valid.ready (values _ _ h p p') T,
      ih (h.past (h.inputs past)) valid.rest late]

theorem Control.later_iff (split : K.runs w=l++F::r) :
    G∈r ↔ G.Yes R w (2*K.pre) ∧ F.Before G := by
  have ordered := K.runs_sorted w
  rw [split] at ordered
  obtain ⟨_,u,v⟩ := List.pairwise_append.mp ordered
  obtain ⟨j,_⟩ := List.pairwise_cons.mp u
  rw [←K.mem_runs,split]
  constructor
  · intro mem
    exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ mem),j G mem⟩
  rintro ⟨mem,late⟩
  rcases List.mem_append.mp mem with early|atOrAfter
  · exact (late.asymmetric (v G early F List.mem_cons_self)).elim
  rcases List.mem_cons.mp atOrAfter with eq|tail
  · subst G
    exact (Run.Before.irrefl _ late).elim
  exact tail

namespace Firm
variable (h : Firm K w w' a b F G)
include h

theorem following (left : K.runs w=l++F::r) (right : K.runs w'=l'++G::r') :
    Batch K w w' a b r r' := by
  have first := K.runs_sorted w
  have second := K.runs_sorted w'
  rw [left] at first
  rw [right] at second
  have := h.pair.left
  have := h.strict
  apply Batch.guide (i:=F.lo-a) h.slide
    (List.pairwise_cons.mp (List.pairwise_append.mp first).2.1).2
    (List.pairwise_cons.mp (List.pairwise_append.mp second).2.1).2
  · intro F'
    rw [Control.later_iff left,Run.Before,show a+(F.lo-a)=F.lo by omega]
  intro G'
  rw [Control.later_iff right,Run.Before,show b+(F.lo-a)=G.lo by omega]

end Firm

theorem Panel.At.agree_rest (left : U.At y l r) (right : U'.At y' l' r')
    (firm : Firm K w w' a b U.run U'.run) (values : Copies K w w' a b y y')
    (past : Previous a b (U.run.after K w U.prior) (U'.run.after K w' U'.prior)) :
    U.rest=U'.rest := by
  rw [left.following,right.following]
  apply (firm.following left.split right.split).text firm.slide values past left.rest
  change a≤U.date
  have := firm.strict
  have := U.ok.port_trims
  have := U.ok.early
  have := U.ok.run.offset
  unfold date
  omega

end
end GSH.Mixed.Geom
