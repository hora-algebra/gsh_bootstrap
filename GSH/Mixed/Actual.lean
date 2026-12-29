module

public import GSH.Mixed.Residual

@[expose] public section

/-!
The whole-state transition at an agreeing low on actual
projected frames. Frame data need no knowledge of the number
of intervening pads. In particular a long frame can receive
zero turns of shortening on one reading.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Meter
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M V : Type} {g : RawScale} {R : Raw α g} {K : Geom.Control R}
variable {Y : Meter K} {A B : Run α} {p r : Prior} {w z : Word α}
variable {T : Action α M V}

/-- Ordinary readings required at the two ports. -/
structure Match (Y : Meter K) (A : Run α) (w : Word α) (p : Prior)
    (B : Run α) (z : Word α) (r : Prior) : Prop where
  left : A.Ready K w p
  right : B.Ready K z r
  full : 200≤R.top (A.count R)
  other : 200≤R.top (B.count R)
  phase : A.phase R=B.phase R
  report : Y.Reports (A.plan K w p) (B.plan K z r)

namespace Match
variable (h : Y.Match A w p B z r)
include h

theorem pair : Y.Pair (A.plan K w p) (B.plan K z r) :=
  ⟨h.report,h.left.good,h.right.good,h.full,h.other⟩

theorem qty : A.q=B.q := h.report.qty

theorem word : A.template R=B.template R := by
  rw [←h.left.run.block,←h.right.run.block,h.phase,h.qty]

theorem end_trim :
    (A.count R-(A.plan K w p).v K)*A.q=(B.count R-(B.plan K z r).v K)*B.q := by
  rw [h.qty]
  exact congrArg (· * B.q) h.pair.trim

theorem entry : A.entry R p*A.q=B.entry R r*B.q :=
  by rw [h.qty]; exact congrArg (· * B.q) h.report.start

theorem stamps (sat : Geom.Stable T K) :
    A.initial K w p T=B.initial K z r T ∧ A.terminal K w p T=B.terminal K z r T := by
  have e := h.pair.stamp
  by_cases a : (A.plan K w p).stamp K
  · have b := e.symm.trans a
    have same : T.prod (A.deleted K w p)=T.prod (B.deleted K z r) := by
      rw [Run.deleted,Run.deleted,h.word]
      exact h.pair.stamp_product sat _ a
    simp only [Run.initial,Run.terminal,a,b,h.qty,same]
    exact ⟨trivial,trivial⟩
  · have b := Bool.eq_false_iff.mpr a
    simp [Run.initial,Run.terminal,b,e.symm.trans b]

variable {D P I : Type}
theorem before (sat : Geom.Stable T K) (u : D) :
    (A.frame K w p T u).before=(B.frame K z r T u).before := by
  have start := h.entry
  rw [h.qty] at start
  have same := h.phase
  have first := (h.stamps sat).1
  have extra := h.pair.extra
  simp only [Frame.before,Frame.opening,Run.frame,first,extra,start,h.qty,same] <;> rfl

theorem closing (u : D) :
    (A.frame K w p T u).closing=(B.frame K z r T u).closing := by
  have e : K.kind (A.count R)=K.kind (B.count R) := h.report.status
  simp only [Frame.closing,Run.frame,e,h.end_trim]

variable {q : Inquiry (Symbol α M D g.d) I V} {c : q.Reader}
  (H : Interface c P)

theorem transition (sat : Geom.Stable T K) {Z : Cycle c.Display}
    (lead : Z.start+6*g.d≤Y.cut) (step : Z.step ∣ Y.m) (s : c.Display) (u : D × P) :
    H.walk T s (A.frame K w p T u).emit=H.walk T s (B.frame K z r T u).emit := by
  have last : (A.frame K w p T u).terminal=(B.frame K z r T u).terminal :=
    (h.stamps sat).2
  simp only [Frame.emit,Frame.interior,h.before sat u,last,h.closing (T:=T),
    h.left.writing,h.right.writing,h.word,List.append_assoc]
  rw [←List.append_assoc,←List.append_assoc (as:=(B.frame K z r T u).before)]
  exact h.pair.transport H T lead step s _ _ _

end Match
end
end GSH.Mixed.Cold.Meter
