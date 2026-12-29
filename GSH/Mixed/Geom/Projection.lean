module

public import GSH.Mixed.Geom.BuildFrame
public import GSH.Mixed.Geom.Syntax

@[expose] public section

/-!
Projection of the raw word and of raw intervals between
successive chosen output ports. Payload data are arbitrary,
indexed by raw support and arriving port information.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {g : RawScale} {R : Raw α g}

namespace Control
variable (K : Control R) (w : Word α) (T : Action α M V) (y : Run α → Prior → D)

def step (p : Prior) (A : Run α) : Tape α M D g.d :=
  Tape.plain (part w p.out (A.input R p)) ++ (A.frame K w p T (y A p)).emit

def stream : Prior → List (Run α) → Tape α M D g.d
  | _, [] => []
  | p, A::l => K.step w T y p A ++ stream (A.after K w p) l

def next : Prior → List (Run α) → Prior
  | p, [] => p
  | p, A::l => next (A.after K w p) l

def interval (p : Prior) (l : List (Run α)) (r : Nat) : Tape α M D g.d :=
  K.stream w T y p l ++ Tape.plain (part w (K.next w p l).out r)

def project : Tape α M D g.d := K.interval w T y .first (K.runs w) w.length

inductive Valid : Prior → List (Run α) → Prop where
  | nil {p : Prior} : Valid p []
  | cons {p : Prior} {A : Run α} {l : List (Run α)} :
      A.Ready K w p → Valid (A.after K w p) l → Valid p (A::l)

theorem stream_append (p : Prior) (l r : List (Run α)) :
    K.stream w T y p (l++r) =
      K.stream w T y p l ++ K.stream w T y (K.next w p l) r := by
  induction l generalizing p with
  | nil => rfl
  | cons A l ih => simp only [List.cons_append,stream,next,ih,List.append_assoc]

theorem next_append (p : Prior) (l r : List (Run α)) :
    K.next w p (l++r) = K.next w (K.next w p l) r := by
  induction l generalizing p with
  | nil => rfl
  | cons A l ih => exact ih _

theorem interval_append (p : Prior) (l r : List (Run α)) (n : Nat) :
    K.interval w T y p (l++r) n =
      K.stream w T y p l ++ K.interval w T y (K.next w p l) r n := by
  rw [interval,stream_append,next_append,List.append_assoc]
  rfl

theorem interval_cons (p : Prior) (A : Run α) (l : List (Run α)) (n : Nat) :
    K.interval w T y p (A::l) n =
      K.step w T y p A ++ K.interval w T y (A.after K w p) l n := by
  rw [interval,stream,List.append_assoc]
  rfl

theorem run_valid : K.Valid w .first (K.runs w) := by
  suffices ∀ (l : List (Run α)) (p : Prior), l.Pairwise Run.Before →
      (∀ A ∈ l, A.Ready K w p) → K.Valid w p l by
    exact this _ _ (K.runs_sorted w)
      (fun _ h => ⟨(K.mem_runs w).mp h,Prior.ready_first _ _⟩)
  intro l p sorted ready
  induction l generalizing p with
  | nil => exact .nil
  | cons A l ih =>
    obtain ⟨ord,s⟩ := List.pairwise_cons.mp sorted
    have a := ready A (by simp)
    refine .cons a (ih _ s ?_)
    intro B hb
    exact a.after_ready (ready B (List.mem_cons_of_mem _ hb)).run (ord B hb)

variable {K w} {p : Prior} {l r : List (Run α)} {A : Run α} {n : Nat}
namespace Valid

theorem split (h : K.Valid w p (l++r)) :
    K.Valid w p l ∧ K.Valid w (K.next w p l) r := by
  induction l generalizing p with
  | nil => exact ⟨.nil,h⟩
  | cons A l ih =>
    cases h with
    | cons a b => exact ⟨.cons a (ih b).1,(ih b).2⟩

theorem ready (h : K.Valid w p (A::l)) : A.Ready K w p := by
  cases h with | cons a _ => exact a

theorem rest (h : K.Valid w p (A::l)) : K.Valid w (A.after K w p) l := by
  cases h with | cons _ b => exact b

theorem increasing (h : K.Valid w p l) : p.out ≤ (K.next w p l).out := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons a _ ih =>
    exact Nat.le_trans a.early.1
      (Nat.le_trans a.early.2.1 (Nat.le_trans a.early.2.2.1 ih))

theorem within (h : K.Valid w p l) (s : p.out ≤ w.length) : (K.next w p l).out ≤ w.length := by
  induction h with
  | nil => exact s
  | cons a _ ih => exact ih a.within

theorem stream_syntax (h : K.Valid w p l) : Tape.WellFormed (80*g.base) (K.stream w T y p l) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    rw [stream,step,List.append_assoc]
    exact (Tape.WellFormed.plain _).append (.frame a.admissible ih)

theorem interval_syntax (h : K.Valid w p l) :
    Tape.WellFormed (80*g.base) (K.interval w T y p l n) :=
  (h.stream_syntax T y).append (Tape.WellFormed.plain _)

variable {T}

theorem interval_prod (h : K.Valid w p l) (laws : Laws T) (sat : Stable T K)
    (last : (K.next w p l).out ≤ n) :
    Tape.prod T (K.interval w T y p l n) = T.prod (part w p.out n) := by
  induction h with
  | nil => exact Tape.prod_plain T _
  | @cons p A l a b ih =>
    have t := b.increasing
    change A.output K w p ≤ (K.next w (A.after K w p) l).out at t
    have end_le := Nat.le_trans t last
    have mid_le := Nat.le_trans a.early.2.1 a.early.2.2.1
    rw [interval_cons,step,Tape.prod_append laws,Tape.prod_append laws,Tape.prod_plain,
      a.frame_prod laws sat,ih last,←T.append,part_append w a.early.1 mid_le,←T.append]
    exact congrArg T.prod (part_append w (Nat.le_trans a.early.1 mid_le) end_le)

end Valid

theorem project_syntax (K : Control R) (w : Word α) :
    Tape.WellFormed (80*g.base) (K.project w T y) := (K.run_valid w).interval_syntax T y

theorem project_prod (K : Control R) (w : Word α) {T : Action α M V}
    (laws : Laws T) (sat : Stable T K) :
    Tape.prod T (K.project w T y) = T.prod w := by
  have last := (K.run_valid w).within (Nat.zero_le _)
  rw [project,(K.run_valid w).interval_prod y laws sat last]
  simp [Prior.first,part]

end Control
end
end GSH.Mixed.Geom
