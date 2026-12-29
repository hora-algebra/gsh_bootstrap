module

public import GSH.Mixed.Geom.TracePhase

@[expose] public section

/-! An unmarked small-period comparison forces the phase of any
nearby deleting group. For a large comparison the sparse one-copy
test makes a large, unlike first group stamp mandatory. -/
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

abbrev Across (T : Action α M V) (R : Raw α g)
    (t : Tape α M D g.d) (c q : Nat) (f : Line α) :=
  CleanRun T R t (c-2*g.d) (c+3*g.d) q f

namespace Group.Trace
variable (trace : Trace K w B U.prior c U.start) (e : U.run=B.run)
    (clean : Across T R t c q f)
include trace e clean

theorem small_phase (pads : 0<B.z) (tiny : B.x*B.run.q≤2*g.d) (small : q≤K.Q₀) :
    atGap B.run (B.first R) c=f := by
  have size := trace.bounds e
  have del : 0<U.erased := by
    rw [trace.erased e]
    exact Nat.mul_pos pads K.scales.1
  have yes := clean.deleted (B:=U) small del (by omega) (by omega)
  exact (trace.phase e).symm.trans yes.2

theorem tiny_right (tiny : B.x*B.run.q≤2*g.d) (different : B.run.q≠q) :
    B.y*B.run.q<5*g.d := by
  have := trace.bounds e
  have := U.geometry
  have := clean.small
  have := U.ok.run.small
  apply Nat.lt_of_not_ge
  intro long
  have seen := clean.sees (B:=U) (by omega)
  exact different (e ▸ seen.1)

theorem no_zero_left (pads : 0<B.z) (zero : B.x=0) (large : K.Q₀<B.run.q) : False := by
  have size := trace.bounds e
  rw [zero,Nat.zero_mul] at size
  have := g.positive
  have out := trace.cap.2 large
  have term : (U.run.plan K w U.prior).e K=(U.run.plan K w U.prior).cap K := by
    have same := trace.valid.1.first_input (p:=U.prior)
      (by have e' := trace.entry;rw [Good.left_length,zero,Nat.zero_mul] at e';omega)
    have capEq := trace.valid.1.pos_le.mp (Nat.le_of_eq out)
    have capEq' := trace.valid.1.pos_le.mp (Nat.le_of_eq out.symm)
    change B.x+B.z*g.period≤ _ at capEq'
    change _≤B.x+B.z*g.period at capEq
    rw [e,Plan.e,trace.valid.delete trace.small trace.entry]
    change B.run.entry R U.prior+B.z*g.period=_
    omega
  have del : 0<U.erased := by rw [trace.erased e];exact Nat.mul_pos pads K.scales.1
  have stamp : (U.run.plan K w U.prior).stamp K=true :=
    decide_eq_true (show 0<U.erased ∧ (U.run.plan K w U.prior).m K<K.τ₀ from
      ⟨del,by rw [Plan.m,term,Nat.sub_self];exact K.scales.2.2.1⟩)
  have cap := (U.ok.good.stamped stamp).1
  have eq : U.date=U.edge := by rw [Panel.date,Panel.edge,Run.output,Run.eraseEnd,cap,term]
  have := U.relation
  have t := clean.at_end (B:=U) (by omega) (by omega)
  exact (U.back.mpr ⟨stamp,by rw [e]; exact large⟩) t

end Group.Trace
end
end GSH.Mixed.Geom
