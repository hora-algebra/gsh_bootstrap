module

public import GSH.Mixed.Geom.StampCap

@[expose] public section

/-! Position of the first supplementary mark. If the predecessor
is a high arm we use either its key and the true prior support or
the suffix property of its shifted gap. At an internal junction
the aligned phase of the preceding group suffices. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b : Nat} {G : Run α} {B Q : Group α} {P : Pins K}
  {l r : List (Run α)}

namespace Group

def Close (K : Control R) (w : Word α) (B : Group α) (p : Prior) :=
  (B.run.plan K w p).extra K=true → B.first R≤B.run.input R p+400*K.Q₀

theorem Good.extra (good : B.Good K w) (small : B.Small g)
    (mark : (B.run.plan K w p).extra K=true) :
    B.run.q≤K.Q₀ ∧ B.first R≤B.run.start R+20*g.d ∧
    p.near (B.run.start R) g.d = true := by
  have e : B.run.q≤K.Q₀ ∧ 0<(B.run.plan K w p).del K ∧
      B.run.count R%g.period*B.run.q ≤20*g.d ∧ p.near (B.run.start R) g.d=true :=
    of_decide_eq_true mark
  have short : B.x+B.y<g.period := by unfold Small at small;have := K.scales;omega
  rw [(good.quotient short).2,Nat.add_mul] at e
  rw [Good.left_length]
  exact ⟨e.1,by omega,e.2.2.2⟩

theorem Meets.close (P : Pins K) (meet : Meets K w B Q) (small : Q.Small g)
    (p : Prior) : Close K w Q p := by
  intro mark
  obtain ⟨tiny,_,_⟩ := meet.right.extra small mark
  have sense := P.robust meet.left.1 meet.left.last_aligned
  have := meet.earlier
  unfold Run.Before at this
  have := meet.left.bounds
  have := meet.right.bounds
  have := meet.junction
  have start : Q.run.start R≤Q.run.input R p := Q.run.pos_start R _
  have sep := Pins.separate (b:=Q.run.start R) meet.left.1 meet.right.1
    (fun e => Run.Before.irrefl Q.run (e ▸ meet.earlier)) sense tiny (by omega) (by omega) (by omega) (by omega)
  omega

theorem neighbor (pos : K.runs w=l++F::r)
    (near : (K.next w .first l).near (F.start R) g.d=true) :
    ∃ G : Run α, G.Yes R w (2*K.pre) ∧ G.Before F ∧ F.start R≤G.stop R+3*g.d := by
  have ne : l≠[] := by
    intro eq
    rw [eq] at near
    contradiction
  have nonempty : ∃ u G, l=u++[G] := by
    rw [←List.reverse_reverse l]
    cases h : l.reverse with
    | nil => exact (ne (by simpa using congrArg List.reverse h)).elim
    | cons f u => exact ⟨_,_,List.reverse_cons⟩
  obtain ⟨u,G,rfl⟩ := nonempty
  have sorted := K.runs_sorted w
  have valid := K.run_valid w
  rw [pos] at sorted valid
  have yes := valid.split.1.split.2.ready.run
  have order := (List.pairwise_append.mp sorted).2.2 G (by simp) F (by simp)
  rw [Control.next_append] at near
  exact ⟨G,yes,order,Prior.near_next _ _ _ _ |>.mp near⟩

theorem Good.near (good : B.Good K w) (small : B.Small g)
    (shape : PriorShape P w (B.first R)) (pos : K.runs w=l++B.run::r) :
    Close K w B (K.next w .first l) := by
  intro mark
  obtain ⟨tiny,short,near⟩ := good.extra small mark
  have := K.wide
  have := g.positive
  have := good.bounds
  have start : B.run.start R≤B.run.input R (K.next w .first l) := B.run.pos_start R _
  cases shape with
  | @ordinary s i align key left right =>
    obtain ⟨G,yes,prior,hi⟩ := neighbor pos near
    have := yes.inner (by omega)
    have := yes.extent (by omega)
    have := yes.ordered good.1 (by omega) prior
    exact (yes.no_key align (by omega) (by omega) key).elim
  | @shifted F h =>
    have := h.past
    have := h.live
    have := h.support.offset
    have ne : F≠B.run := by intro e;subst F;omega
    have robust := P.permitted h.support h.legal
    have sep := Pins.separate (b:=B.run.start R) h.support good.1 ne robust tiny
      (by omega) (by omega) (by omega) (by omega)
    omega

end Group
end
end GSH.Mixed.Geom
