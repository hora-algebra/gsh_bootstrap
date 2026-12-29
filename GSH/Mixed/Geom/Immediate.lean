module

public import GSH.Mixed.Geom.Canonical

@[expose] public section

/-!
The first possible disruptive deletion has to start on or before
the natural break. Delimiters of later passive or active intervals
need not be inspected when the first step is unshortened.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
namespace Panel
variable {y : Run α → Prior → D} {B B' : Panel K w T t} {l r : List (Run α)}

theorem before_gap (active : B.frame.kind≠.passive)
    (bound : x≤w.length) (long : B.run.hi<x)
    (raw : B.rest=Tape.plain (part w B.date x)++v) : B.LiteralEnd := by
  apply clear_tail (n:=x) (r:=(scan T none v).1) active
  · rw [raw,decorated_append,decorated_plain,lastGap_plain]
  · rw [raw,delay_plain,part_length w bound]
    omega
  · exact Or.inl long
  · exact bound

def Undisturbed (B : Panel K w T t) : Prop :=
  ∀ F : Run α, B.run.Before F → F.Yes R w (2*K.pre) →
    F.input R (B.run.after K w B.prior) ≤ B.run.hi →
    (F.plan K w (B.run.after K w B.prior)).del K=0

theorem Actual.literal (act : B.Actual y) (active : B.frame.kind≠.passive)
    (safe : B.Undisturbed) : B.LiteralEnd := by
  obtain ⟨l,r,h⟩ := act
  have after := h.following
  cases r with
  | nil =>
    apply B.before_end active
    exact after
  | cons F r =>
    have step := h.rest.ready
    have before := h.later F (by simp)
    rw [Control.interval_cons] at after
    by_cases far : B.run.hi<F.input R (B.run.after K w B.prior)
    · rw [Control.step,List.append_assoc] at after
      exact before_gap active (Nat.le_trans (Nat.le_trans step.early.2.1 step.early.2.2.1)
        step.within) far after
    · exact before_straight active before step (safe _ before step.run (Nat.le_of_not_gt far)) after

def Safe (K : Control R) (w : Word α) (F : Run α) : Prop :=
  ∀ G : Run α, F.Before G → G.Yes R w (2*K.pre) →
    G.lo≤F.hi → G.count R<g.period

theorem clear_count (small : F.count R<g.period) :
    (F.plan K w p).del K=0 := by
  unfold Plan.del
  have n : ¬ K.attempt (F.plan K w p).n := by
    intro h
    have left : 1≤F.count R/g.period := h.1
    rw [Nat.div_eq_of_lt small] at left
    contradiction
  exact ite_eq_right (fun h => n h.1)

theorem Safe.local_clear (safe : Safe K w B.run) : B.Undisturbed := by
  intro G before tested near
  exact clear_count (safe _ before tested (Nat.le_trans tested.offset.1
    (Nat.le_trans (G.pos_start R _) near)))

end Panel
end
end GSH.Mixed.Geom
