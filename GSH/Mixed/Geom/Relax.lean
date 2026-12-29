module

public import GSH.Mixed.Geom.Curb

@[expose] public section

/-! Either the two previous records match or they are
both in the window where a later first input needs no
such record. -/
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


def Capped (g : RawScale) (a : Nat) (p : Prior) :=
  p.out≤a+curb g ∧ ∀ r, p.last=some r → r≤a+curb g

def Relax (g : RawScale) (a b : Nat) (p p' : Prior) :=
  Previous a b p p' ∨ Capped g a p ∧ Capped g b p'

theorem Bank.capped (h : Bank K w a) (l : List (Run α))
    (valid : K.Valid w .first l) (past : ∀ F∈l, F.Yes R w (2*K.pre) ∧ F.lo≤a) :
    Capped g a (K.next w .first l) := by
  rcases List.eq_nil_or_concat l with rfl|⟨l',F,e⟩
  · exact ⟨Nat.zero_le _,fun _ e => by contradiction⟩
  · rw [List.concat_eq_append] at e
    subst l
    obtain ⟨yes,early⟩ := past F (by simp)
    have := h.stop F yes early
    have := K.wide
    have := g.positive
    have := yes.inner (by omega)
    rw [Control.next_append]
    change Capped g a (F.after K w (K.next w .first l'))
    unfold Capped Run.after
    dsimp only
    refine ⟨?_,by intro r eq;obtain rfl := Option.some.inj eq;omega⟩
    exact Nat.le_trans valid.split.2.ready.early.2.2.2 (by omega)

theorem Capped.cold (h : Capped g a p) (yes : F.Yes R w L)
    (far : a+inward g<F.lo) : F.entry R p=0 ∧ p.near (F.start R) g.d=false := by
  have := allowances g
  have := yes.offset
  have := h.1
  refine ⟨yes.first_input (by omega),?_⟩
  unfold Prior.near
  cases eq : p.last with
  | none => rfl
  | some v =>
    have := h.2 _ eq
    simp only [decide_eq_false_iff_not]
    omega

theorem Firm.late_input (h : Firm K w w' a b F G) (past : Relax g a b p p')
    (far : a+inward g<F.lo) : Inputs R F G p p' := by
  rcases past with exact'|⟨l,r⟩
  · exact h.inputs exact'
  obtain ⟨x,y⟩ := l.cold h.ok far
  obtain ⟨z,t⟩ := r.cold h.good (by have := h.pair.left;omega)
  exact ⟨x.trans z.symm,y.trans t.symm⟩

theorem Firm.restored (h : Firm K w w' a b F G) (bank : Bank K w a)
    (past : Relax g a b p p') :
    Previous a b (F.after K w p) (G.after K w' p') ∧
      (F.plan K w p).del K=(G.plan K w' p').del K := by
  by_cases far : a+inward g<F.lo
  · have op := h.late_input past far
    exact ⟨h.past op,by rw [h.plan op]⟩
  have small := bank.small h.ok h.strict (by omega)
  have small' : G.count R<g.period := by rw [←h.count];exact small
  exact ⟨h.close small p p',(Plan.del_lt small).trans (Plan.del_lt small').symm⟩

theorem Batch.balance (h : Batch K w w' a b l r) (bank : Bank K w a)
    (past : Relax g a b p p') :
    Relax g a b (K.next w p l) (K.next w' p' r) := by
  induction h generalizing p p' with
  | nil => exact past
  | cons h _ ih => exact ih (.inl (h.restored bank past).1)

end
end GSH.Mixed.Geom
