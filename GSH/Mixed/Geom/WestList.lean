module

public import GSH.Mixed.Geom.LateFactor
public import GSH.Mixed.Geom.Shapes

@[expose] public section

/-! Before the end of a sending factor use just the supports
with a witnessed terminal disagreement. This ordered list is
an exact prefix, even if the last interval clips others. -/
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

namespace Control
variable (K : Control R) (w : Word α) (a : Nat)

def closedRuns := (K.runs w).filter (fun F => decide (F.hi<a))

def westTape (T : Action α M V) (y : Run α → Prior → D) :=
  K.interval w T y .first (K.closedRuns w a) a

theorem closed_mem : F∈K.closedRuns w a ↔ F.Yes R w (2*K.pre) ∧ F.hi<a := by
  simp [closedRuns,K.mem_runs]

theorem closed_order : (K.closedRuns w a).Pairwise Run.Before := (K.runs_sorted w).filter _

theorem closed_prefix :
    ∃ r, K.runs w=K.closedRuns w a++r ∧ ∀ F∈r, a≤F.hi := by
  have general : ∀ l : List (Run α), l.Pairwise Run.Before →
      (∀ F∈l, F.Yes R w (2*K.pre)) →
      ∃ r, l=l.filter (fun F => decide (F.hi<a))++r ∧ ∀ F∈r, a≤F.hi := by
    intro l sorted ok
    induction l with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons F l ih =>
      obtain ⟨early,ordered⟩ := List.pairwise_cons.mp sorted
      have yes := ok F List.mem_cons_self
      by_cases endAt : F.hi<a
      · obtain ⟨r,eq,late⟩ := ih ordered (fun G mem => ok G (List.mem_cons_of_mem _ mem))
        exact ⟨r,by rw [List.filter_cons_of_pos (by simp [endAt]),List.cons_append,←eq],late⟩
      have later : ∀ G∈F::l, a≤G.hi := by
        intro G mem
        rcases List.mem_cons.mp mem with rfl|inList
        · omega
        have g' := ok G mem
        have := K.wide
        have := g.positive
        have := yes.ordered g' (by omega) (early G inList)
        have := g'.extent (by omega)
        omega
      have discard : (F::l).filter (fun G => decide (G.hi<a))=[] := by
        apply List.eq_nil_of_length_eq_zero
        by_cases empty : (F::l).filter (fun G => decide (G.hi<a))=[]
        · rw [empty];rfl
        obtain ⟨G,h⟩ := List.exists_mem_of_ne_nil _ empty
        obtain ⟨mem,lt⟩ := List.mem_filter.mp h
        exact False.elim (Nat.not_lt_of_ge (later G mem) (of_decide_eq_true lt))
      exact ⟨_,by rw [discard,List.nil_append],later⟩
  exact general _ (K.runs_sorted w) (fun _ mem => (K.mem_runs w).mp mem)

theorem closed_valid : K.Valid w .first (K.closedRuns w a) := by
  obtain ⟨r,eq,_⟩ := K.closed_prefix w a
  have valid := K.run_valid w
  rw [eq] at valid
  exact valid.split.1

theorem closed_cut : (K.next w .first (K.closedRuns w a)).out≤a := by
  suffices ∀ (l : List (Run α)) (p : Prior), p.out≤a → K.Valid w p l →
      (∀ F∈l, F.hi<a) → (K.next w p l).out≤a from
    this _ _ (Nat.zero_le _) (K.closed_valid w a) (fun _ mem => ((K.closed_mem w a).mp mem).2)
  intro l p early valid known
  induction valid with
  | nil => exact early
  | @cons p F l yes _ ih =>
    apply ih _ (fun _ h => known _ (List.mem_cons_of_mem _ h))
    have := yes.inner
    have := yes.early
    have := known _ List.mem_cons_self
    change F.output K w p≤a
    omega

theorem west_syntax (T : Action α M V) (y : Run α → Prior → D) :
    WellFormed (80*g.base) (K.westTape w a T y) :=
  (K.closed_valid w a).interval_syntax T y

end Control

theorem Fragment.closed (u : Fragment R w w' 0 a) (K : Control R) :
    K.closedRuns w a=K.closedRuns w' a := by
  apply Run.Before.sequence (K.closed_order w a) (K.closed_order w' a)
  intro F
  rw [K.closed_mem,K.closed_mem]
  exact and_congr_left (fun hi => u.exact (.inl rfl) hi)

end
end GSH.Mixed.Geom
