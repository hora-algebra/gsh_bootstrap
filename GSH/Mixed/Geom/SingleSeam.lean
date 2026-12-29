module

public import GSH.Mixed.Geom.Deep
public import GSH.Mixed.Geom.MergeBoth

@[expose] public section

/-! One-sided guarded strips. Their tests do not rely on
whether the adjoining low incidence actually erases. -/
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
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}

def CoverLeft (R : Raw α g) (w : Word α) (n a : Nat) :=
  n≤a ∧ ∃ d m, Bare R w d a m ∧ m+2*g.d≤g.period ∧ d+g.d+m*g.d≤n

def CoverRight (R : Raw α g) (w : Word α) (b n : Nat) :=
  b≤n ∧ n≤w.length ∧ ∃ d m, Bare R w b d m ∧ m+2*g.d≤g.period ∧ n+g.d+m*g.d≤d

theorem CoverLeft.prefix (guard : CoverLeft R w n (B.first R))
    (good : B.Good K w) (pos : K.runs w=l++B.run::r) :
    SameEnd R l n := by
  obtain ⟨inward,d,m,bare,short,room⟩ := guard
  intro F mem reach
  have order := K.runs_sorted w
  have inside : F∈K.runs w := by rw [pos];exact List.mem_append_left _ mem
  rw [pos] at order
  have yes := (K.mem_runs w).mp inside
  have earlier := (List.pairwise_append.mp order).2.2 F mem B.run List.mem_cons_self
  have := K.wide
  have := g.positive
  have := yes.ordered_aligned good.1 (by omega) (by omega) earlier
  have := good.bounds
  exact Nat.lt_of_lt_of_le (bare.near_end yes (by omega) (by omega) (by omega)) short

theorem CoverRight.suffix (guard : CoverRight R w (B.last R) n)
    (good : B.Good K w) (pos : K.runs w=l++B.run::r) :
    Unchanged R r n := by
  obtain ⟨inward,_,d,m,bare,short,room⟩ := guard
  intro F mem start
  have order := K.runs_sorted w
  have inside : F∈K.runs w := by
    rw [pos];exact List.mem_append_right _ (List.mem_cons_of_mem _ mem)
  rw [pos] at order
  have yes := (K.mem_runs w).mp inside
  have earlier := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 F mem
  have := K.wide
  have := g.positive
  have := good.1.ordered_aligned yes (by omega) (by omega) earlier
  have := good.bounds
  exact Nat.lt_of_lt_of_le (bare.near_start yes (by omega) (by omega) (by omega)) short

namespace Group.Sender
variable (send : Sender K w B)
include send

theorem tail_drift (ready : B.run.Ready K w p) (past : B.last R≤x) :
    K.drift w x p [B.run]=K.loss w p [B.run] := by
  have := send.before ready
  have := ready.erase_length
  rw [Control.drift,Control.loss,Control.drift,Control.loss]
  omega

theorem after_drift (pos : K.runs w=l++B.run::r) (past : B.last R≤x) :
    K.drift w x .first (l++[B.run])=K.loss w .first (l++[B.run]) := by
  have valid := K.run_valid w
  rw [pos] at valid
  have enter := send.enter valid.split.2.ready
  have := send.good.bounds
  rw [Control.drift_append,Control.loss_append,valid.split.1.drift_loss (by omega),
    send.tail_drift valid.split.2.ready past]

end Group.Sender

theorem Straight.no_bridge (h : Straight K w b n₂)
    (text : t=K.project w T y) (act : U.Actual y) (active : U.frame.kind≠.passive)
    (past : K.coord w b<U.stop) (reach : U.stop+4*g.d≤K.coord w n₂) :
    ¬bridge T R.letter t U.stop := by
  have := act.coords
  have := g.positive
  have first : b<U.date := by
    apply Nat.lt_of_not_ge
    intro early
    have := K.coord_mono w early
    omega
  have endAt : U.date<n₂ := by
    apply Nat.lt_of_not_ge
    intro late
    have := K.coord_mono w late
    omega
  have := K.coord_mono w (Nat.le_of_lt endAt)
  have := U.leave
  have := U.frame.endTrim.isLt
  have := U.ok.inner
  have := U.ok.run.small
  have := U.point
  have a := h.fix U.date (by omega) (by omega)
  have z := h.fix U.run.hi (by omega) (by omega)
  have e := h.read text (x:=U.run.hi) (by omega) (by omega)
  intro hit
  have := h.live
  have fail := U.ok.run.support.ends (by omega)
  unfold Control.Read at e
  rw [show K.coord w U.run.hi=U.last by omega] at e
  exact fail (e.2.symm.trans (Panel.continuation active hit).1)

end
end GSH.Mixed.Geom
