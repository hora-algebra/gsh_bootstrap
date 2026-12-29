module

public import GSH.Mixed.Geom.SeamRun

@[expose] public section

/-! In the presence of an earlier, different true support through
the physical gap, the preceding-alignment field must be set. -/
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
  {U : Panel K w T t} {a b c q : Nat} {B : Group α} {P : Pins K} {f : Line α}

theorem Panel.Actual.near_of_before (h : U.Actual y)
    (yes : F.Yes R w (2*K.pre)) (before : F.Before U.run)
    (seen : U.run.start R≤F.hi) :
    U.prior.near (U.run.start R) g.d=true := by
  obtain ⟨l,r,h⟩ := h
  have sorted := K.runs_sorted w
  have mem := (K.mem_runs w).mpr yes
  rw [h.split] at sorted mem
  have inL := Run.Before.ordered sorted mem before
  have ne : l≠[] := List.ne_nil_of_mem inL
  have nonempty : ∃ u G, l=u++[G] := by
    rw [←List.reverse_reverse l]
    cases h : l.reverse with
    | nil => exact (ne (by simpa using congrArg List.reverse h)).elim
    | cons f u => exact ⟨_,_,List.reverse_cons⟩
  obtain ⟨u,G,rfl⟩ := nonempty
  have last := h.before.split.2.ready.run
  have := K.wide
  have := g.positive
  have := yes.inner (by omega)
  have := yes.small
  rw [h.fromPrior,Control.next_append]
  apply (Prior.near_next _ _ _ _).mpr
  rcases List.mem_append.mp inL with e|e
  · have order := (List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2
      F e G (by simp)
    have := yes.ordered_aligned last (by omega) (by omega) order
    have := last.span
    omega
  have same : F=G := by simpa using e
  subst G
  omega

theorem Shifted.unlike (shifted : Shifted P w a F)
    (good : B.Good K w) (first : B.first R=a) (diff : B.run≠F) :
    B.x*B.run.q<2*g.d ∧ F.Before B.run := by
  have := shifted.past
  have := shifted.live
  have := shifted.support.offset
  have := good.bounds
  have := Group.Good.left_length B R
  have e : a<B.run.lo+2*g.d :=
    Nat.lt_of_not_ge (fun h => diff (good.1.unique shifted.support (by omega)))
  exact ⟨by omega,by unfold Run.Before;omega⟩

theorem Group.Trace.no_tiny (trace : Group.Trace K w B U.prior c U.start)
    (e : U.run=B.run) (act : U.Actual y)
    (clean : Across T R t c q f) (pads : 0<B.z)
    (tiny : B.x*B.run.q≤2*g.d) (small : B.run.q≤K.Q₀) (different : B.run.q≠q)
    (earlier : F.Yes R w (2*K.pre)) (before : F.Before B.run) (seen : B.first R≤F.hi) :
    False := by
  have := trace.bounds e
  have := g.positive
  have := trace.tiny_right e clean tiny different
  have := trace.valid.bounds
  have near := act.near_of_before earlier (by rw [e];exact before) (by rw [e];omega)
  have del : 0<U.erased := by rw [trace.erased e];exact Nat.mul_pos pads K.scales.1
  have low : B.x+B.y<g.period := by
    have := trace.small
    unfold Group.Small at this
    have := K.scales
    omega
  have trueMark : U.frame.extra=true := by
    change (U.run.plan K w U.prior).extra K=true
    apply decide_eq_true
    refine ⟨by change U.run.q≤K.Q₀;rw [e];exact small,del,?_,near⟩
    change U.run.count R%g.period*U.run.q≤20*g.d
    rw [e,(trace.valid.quotient low).2,Nat.add_mul]
    omega
  have absent := clean.at_start (B:=U) (by omega) (by omega)
  rw [trueMark] at absent
  cases absent.1

end
end GSH.Mixed.Geom
