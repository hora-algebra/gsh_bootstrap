module

public import GSH.Mixed.Geom.ClearEnd

@[expose] public section

/-! Bind a panel to its unique position in the complete raw
enumeration. Both directions use the actual list, so adjacent
panels have their exact shared port information. -/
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
variable {y : Run α → Prior → D} {B B' : Panel K w T t}
  {r l q : List (Run α)} {k : Kind} {m : Fin (3*g.d+1)} {d : D}

structure At (B : Panel K w T t) (y : Run α → Prior → D) (l r : List (Run α)) : Prop where
  split : K.runs w=l++B.run::r
  fromPrior : B.prior=K.next w .first l
  recorded : B.data=y B.run B.prior
  preceding : B.left=K.before w T y .first l B.run
  following : B.rest=K.interval w T y (B.run.after K w B.prior) r w.length

def Actual (B : Panel K w T t) (y : Run α → Prior → D) : Prop :=
  ∃ l r, B.At y l r

theorem at_list (e : t=K.project w T y) (pos : K.runs w=l++F::r) :
    ∃ B : Panel K w T t, B.At y l r ∧ B.run=F := by
  subst t
  have valid := K.run_valid w
  rw [pos] at valid
  rw [Control.project]
  suffices ∀ q, q=l++F::r →
      ∃ B : Panel K w T (K.interval w T y .first q w.length), B.At y l r ∧ B.run=F by
    exact this _ pos
  intro q eq
  subst q
  exact ⟨Control.panel T y valid _,⟨pos,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem at_run (e : t=K.project w T y) (f : F.Yes R w (2*K.pre)) :
    ∃ B : Panel K w T t, B.Actual y ∧ B.run=F := by
  obtain ⟨l,r,pos⟩ := List.append_of_mem ((K.mem_runs w).mpr f)
  obtain ⟨B,h,eq⟩ := at_list e pos
  exact ⟨B,⟨l,r,h⟩,eq⟩

theorem at_out (e : t=K.project w T y) (out : Finished t x k m d v) :
    ∃ B : Panel K w T t, B.Actual y ∧ x=B.stop ∧ k=B.frame.kind ∧
      m=B.frame.endTrim ∧ d=B.data ∧ v=B.rest := by
  rw [e] at out
  obtain ⟨l,F,r,pos,spot,kind,trim,stored,tail⟩ := Control.output_source out
  obtain ⟨B,h,rfl⟩ := at_list e pos
  have p := h.fromPrior
  rw [←p] at spot kind trim stored tail
  refine ⟨B,⟨l,r,h⟩,?_,?_,?_,stored.trans h.recorded.symm,tail.trans h.following.symm⟩
  · unfold stop frame endAt headAt
    rw [h.preceding,h.recorded]
    unfold Tape.width at spot
    omega
  · rw [frame,h.recorded,kind]
  · rw [frame,h.recorded,trim]

theorem at_port {a : Nat} (e : t=K.project w T y) (U : Port t a) :
    ∃ B : Panel K w T t, B.Actual y ∧ U.x=B.stop ∧ U.k=B.frame.kind ∧
      U.j=B.frame.endTrim ∧ U.data=B.data ∧ U.rest=B.rest :=
  at_out e U.read

namespace At
variable (h : B.At y l r)
include h

theorem project : t=K.project w T y := by
  have eq := B.text
  rw [h.recorded,h.preceding,h.following,h.fromPrior] at eq
  exact eq.trans (by rw [Control.project,h.split,K.panel_eq])

theorem before : K.Valid w .first l := by
  have v := K.run_valid w
  rw [h.split] at v
  exact v.split.1

theorem rest : K.Valid w (B.run.after K w B.prior) r := by
  have v := K.run_valid w
  rw [h.split] at v
  rw [h.fromPrior]
  exact v.split.2.rest

theorem earlier : ∀ F∈l, F.Before B.run := by
  have sorted := K.runs_sorted w
  rw [h.split] at sorted
  exact fun F mem => (List.pairwise_append.mp sorted).2.2 F mem _ (by simp)

theorem later : ∀ F∈r, B.run.Before F := by
  have sorted := K.runs_sorted w
  rw [h.split] at sorted
  exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1

theorem shift :
    B.start+K.loss w .first l=B.first ∧
    B.stop+K.loss w .first l+B.erased*B.run.q=B.date := by
  have input := B.ok.early.1
  have bound := Nat.le_trans (Nat.le_trans B.ok.early.2.1 B.ok.early.2.2.1) B.ok.within
  rw [h.fromPrior] at input bound
  have valid := h.before.interval_length T y input bound
  simp only [Prior.first,Nat.zero_add] at valid
  have s : B.start+K.loss w .first l=B.first := by
    rw [start,h.preceding,first,h.fromPrior]
    exact valid
  have := B.advance
  have := B.relation
  exact ⟨s,by omega⟩

end At
end Panel
end
end GSH.Mixed.Geom
