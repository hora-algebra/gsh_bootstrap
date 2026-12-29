module

public import GSH.Mixed.Geom.Displace

@[expose] public section

/-! Surjectivity on the retained tape and exact coordinates at every
real port and every gap in a deleted turn. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


variable {l r : List (Run α)} {y : Run α → Prior → D}
namespace Control

theorem coord_last (text : t=K.project w T y) :
    K.coord w w.length = Tape.headAt t := by
  have final := (K.run_valid w).drift_loss ((K.run_valid w).within (Nat.zero_le _))
  have := K.coord_add w w.length
  have := K.project_length T y w
  unfold Tape.headAt
  rw [text]
  omega

theorem find_coord (text : t=K.project w T y) (bound : x≤Tape.headAt t) :
    ∃ i, i≤w.length ∧ K.coord w i=x := by
  have final := coord_last text
  suffices ∀ j, x≤K.coord w j → ∃ i, i≤j ∧ K.coord w i=x from
    this _ (by omega)
  intro j
  induction j with
  | zero =>
    have := K.coord_add w 0
    intro
    exact ⟨0,by omega,by omega⟩
  | succ j ih =>
    intro e
    change x ≤ K.coord w j.succ at e
    by_cases inRange : x≤K.coord w j
    · obtain ⟨i,b,h⟩ := ih inRange
      exact ⟨i,by omega,h⟩
    have := K.coord_mono w (Nat.le_succ j)
    exact ⟨j.succ,by omega,by omega⟩

end Control

namespace Panel.At
variable {B : Panel K w T t} (h : B.At y l r)
include h

theorem shifts (early : B.prior.out≤x) (late : x≤B.date) :
    K.coord w x + K.loss w .first l + min (B.erased*B.run.q) (x-B.first) = x := by
  have d := K.coord_add w x
  rw [h.split,K.drift_append,h.before.drift_loss (by rw [←h.fromPrior];exact early),
    ←h.fromPrior,Control.drift,h.rest.drift_zero late,Nat.add_zero,←Nat.add_assoc] at d
  exact d

theorem gap (early : B.first≤x) (late : x≤B.edge) : K.coord w x = B.start := by
  have l : B.prior.out≤B.first := B.ok.early.1
  have r : B.edge≤B.date := B.ok.early.2.2.1
  have := h.shifts (Nat.le_trans l early) (Nat.le_trans late r)
  have := h.shift
  have := B.advance
  omega

theorem retained (early : B.edge≤x) (late : x≤B.date) :
    K.coord w x + B.edge=B.start+x := by
  have l : B.prior.out≤B.first := B.ok.early.1
  have := B.advance
  have := h.shifts (by omega) late
  have := h.shift
  omega

theorem coords :
    K.coord w B.first=B.start ∧ K.coord w B.edge=B.start ∧ K.coord w B.date=B.stop := by
  have := B.advance
  have := h.retained (x:=B.date) B.ok.early.2.2.1 (Nat.le_refl _)
  have := B.relation
  exact ⟨h.gap (by omega) (by omega),h.gap (by omega) (by omega),by omega⟩

end Panel.At
end
end GSH.Mixed.Geom
