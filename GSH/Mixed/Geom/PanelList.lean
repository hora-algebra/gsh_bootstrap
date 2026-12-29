module

public import GSH.Mixed.Geom.VisibleRuns

@[expose] public section

/-! Canonical ordered lists of records from the true tape.
The order is the raw one, including consecutive zero-length
passive panels at the same letter coordinate. -/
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
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}
variable {G : Run α} {h k d : Nat}

namespace Panel
variable (text : t=K.project w T y)

def found (F : {F // F∈K.runs w}) : Panel K w T t :=
  Classical.choose (at_run text ((K.mem_runs w).mp F.property))

theorem found_spec (F : {F // F∈K.runs w}) :
    (found text F).Actual y ∧ (found text F).run=F.val :=
  Classical.choose_spec (at_run text ((K.mem_runs w).mp F.property))

def all := (K.runs w).attach.map (found text)

theorem mem_all : U ∈ all text ↔ U.Actual y := by
  rw [all,List.mem_map]
  constructor
  · rintro ⟨F,_,rfl⟩
    exact (found_spec text F).1
  intro act
  let F : {F // F∈K.runs w} := ⟨U.run,(K.mem_runs w).mpr U.ok.run⟩
  exact ⟨F,List.mem_attach _ _,(found_spec text F).1.same_run act (found_spec text F).2⟩

theorem map_all : (all text).map run=K.runs w := by
  have e : run ∘ found text = Subtype.val :=
    funext (fun F => (found_spec text F).2)
  rw [all,List.map_map,e]
  simp

theorem ordered : (all text).Pairwise (fun U Z => U.run.Before Z.run) := by
  have sorted := K.runs_sorted w
  rw [←map_all text,List.pairwise_map] at sorted
  exact sorted

def charged := (all text).filter fun U => decide (U.frame.kind≠.passive)

theorem mem_charged : U∈charged text ↔ U.Actual y ∧ U.frame.kind≠.passive := by
  simp [charged,mem_all text]

theorem live (U : Panel K w T t) (mem : U∈charged text) : LiveRun K w U.run :=
  ⟨U.ok.run,((mem_charged text).mp mem).2⟩

theorem earlier (left : U.Actual y) (right : Z.Actual y)
    (order : U.run.Before Z.run) : U.stop≤Z.start := by
  obtain ⟨l,r,atZ⟩ := right
  have sorted := K.runs_sorted w
  have mem := (K.mem_runs w).mpr U.ok.run
  rw [atZ.split] at sorted mem
  have prior := left.date_le atZ.split (Run.Before.ordered sorted mem order)
  rw [←atZ.fromPrior] at prior
  have le : U.date≤Z.first := Nat.le_trans prior Z.ok.early.1
  have := K.coord_mono w le
  have := left.coords
  have := atZ.coords
  omega

theorem chronological : (charged text).Pairwise (fun U Z => U.stop≤Z.start) := by
  apply List.Pairwise.imp_of_mem _ ((ordered text).filter _)
  intro U Z left right order
  exact earlier ((mem_charged text).mp left).1 ((mem_charged text).mp right).1 order

end Panel
end
end GSH.Mixed.Geom
