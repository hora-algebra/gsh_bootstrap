module

public import GSH.Mixed.Geom.Balance

@[expose] public section

/-! A pivot can be either the first pad group or the genuine
receiving low support. Every unresolved support strictly before
that pivot has count below a full turn. -/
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

theorem closed_end (pos : K.runs w=K.closedRuns w a++F::r) : a≤F.hi := by
  have valid := K.run_valid w
  have ord := K.runs_sorted w
  rw [pos] at valid ord
  exact Nat.le_of_not_gt (fun before => Run.Before.irrefl F
    ((List.pairwise_append.mp ord).2.2 F
      ((K.closed_mem w a).mpr ⟨valid.split.2.ready.run,before⟩) F List.mem_cons_self))

theorem prior_closed (pos : K.runs w=l++G::r) (reach : a≤G.hi) :
    ∃ m, l=K.closedRuns w a++m ∧ ∀ F∈m, a≤F.hi := by
  obtain ⟨q,cut,late⟩ := K.closed_prefix w a
  rcases List.append_eq_append_iff.mp (pos.symm.trans cut) with ⟨m,eq,_⟩|⟨m,eq,post⟩
  · cases m with
    | nil =>
      simp only [List.append_nil] at eq
      exact ⟨[],by simp [eq],by simp⟩
    | cons F m =>
      have ord := K.runs_sorted w
      rw [pos] at ord
      have mem : F∈K.closedRuns w a := by rw [eq];simp
      have earlier := ((K.closed_mem w a).mp mem).2
      have wrong : F=G := by
        have cmp := cut.symm.trans pos
        rw [eq,List.append_assoc,List.cons_append] at cmp
        exact (List.cons.inj (List.append_cancel_left cmp)).1
      subst F
      omega
  exact ⟨m,eq,fun _ mem => late _ (by rw [post];exact List.mem_append_left _ mem)⟩

theorem loss_none (all : ∀ F∈l, F.count R<g.period) (p : Prior) (K : Control R) (w : Word α) :
    K.loss w p l=0 := by
  induction l generalizing p with
  | nil => rfl
  | cons F l ih =>
    have zero : (F.plan K w p).del K=0 := Plan.del_lt (all F List.mem_cons_self)
    rw [loss,zero,Nat.zero_mul,Nat.zero_add,ih (fun _ mem => all _ (List.mem_cons_of_mem _ mem))]

end Control

namespace Balance

theorem pivot (inc : Incoming K w a) (group : B.Good K w) (short : B.x+B.y<g.period)
    (atCut : B.first R=a) (pos : K.runs w=l++B.run::r) (coordinate : c+K.loss w .first l=a) :
    Balance K w a c := by
  have := group.bounds
  obtain ⟨m,eq,later⟩ := Control.prior_closed pos (a:=a) (by omega)
  have := g.positive
  have := K.scales
  have short' : ∀ F∈m, F.count R<g.period := by
    intro F mem
    have old : F∈l := by rw [eq];exact List.mem_append_right _ mem
    obtain ⟨yes,edge,reach⟩ := Control.beside pos old
    have lower := inc.before yes (later _ mem)
    have far : F.stop R < F.pos R (2*g.base+2*g.d) := by
      rw [F.pos_add]
      have := Nat.le_mul_of_pos_right (2*g.d) yes.positive
      omega
    have : F.count R < 2*g.base+2*g.d :=
      Nat.lt_of_not_ge (fun big => Nat.not_le_of_gt far (Run.pos_mono big))
    omega
  rw [eq,Control.loss_append,Control.loss_none short',Nat.add_zero] at coordinate
  refine ⟨by omega,coordinate,?_⟩
  intro F q split p
  rw [eq,List.append_assoc] at pos
  have e := List.append_cancel_left (split.symm.trans pos)
  cases m with
  | nil =>
    have match' := (List.cons.inj e).1
    subst F
    rcases group.either short p with none|all
    · rw [none,Nat.zero_mul,Nat.add_zero]
      omega
    rw [all]
    have := Group.Good.length B R
    omega
  | cons G m =>
    have match' := (List.cons.inj e).1
    subst F
    have none : (G.plan K w p).del K=0 := Plan.del_lt (short' _ List.mem_cons_self)
    rw [none,Nat.zero_mul,Nat.add_zero]
    exact later _ List.mem_cons_self

end Balance
end
end GSH.Mixed.Geom
