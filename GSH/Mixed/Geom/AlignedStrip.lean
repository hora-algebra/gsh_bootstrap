module

public import GSH.Mixed.Geom.Bridge

@[expose] public section

/-! Displacement on exterior portions of prefixes and suffixes.
On the prefix side one must discount all earlier erasures,
including ones in the ambient factor preceding the inspected strip. -/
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
variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b n n₂ c : Nat}

theorem MatchesAt.from_part {u v : Word α} (e : letters t=u++part w n a++v)
    (whereAt : c=u.length+(a-n)) (inside : a≤w.length) :
    MatchesAt R w t n a c := by
  intro x j lo hi pos
  have first : line R.letter (letters t) j =
      line R.letter (part w n a) ((j-u.length:Nat):Int) := by
    unfold line
    rw [e,Int.toNat_natCast,Int.toNat_natCast,List.getElem?_append_left
      (by rw [List.length_append,part_length w inside];omega),List.getElem?_append_right (by omega)]
  rw [first,line_part R.letter w n a _ (by omega) (by omega)]
  unfold shift
  congr 1
  omega

theorem SameEnd.drift (safe : SameEnd R l n) (valid : K.Valid w p l) (late : n≤x) :
    K.drift w x p l=K.loss w p l := by
  induction valid with
  | nil => rfl
  | @cons p F l head tail ih =>
    rw [Control.drift,Control.loss,ih (fun _ m => safe _ (List.mem_cons_of_mem _ m))]
    by_cases short : n<F.stop R
    · have e : (F.plan K w p).del K=0 := Plan.del_lt (safe _ (by simp) short)
      rw [e,Nat.zero_mul,Nat.zero_min]
    have := head.erase_length
    have := head.early
    omega

theorem Control.coord_prefix (safe : SameEnd R l n) (split : K.runs w=l++r) :
    K.coord w n+K.loss w .first l≤n := by
  have valid := K.run_valid w
  rw [split] at valid
  have e := K.coord_add w n
  rw [split,K.drift_append,safe.drift valid.split.1 (Nat.le_refl _)] at e
  omega

theorem Control.coord_early (safe : SameEnd R l n) (split : K.runs w=l++r)
    (late : n≤x) (early : x≤(K.next w .first l).out) :
    K.coord w x+K.loss w .first l=x := by
  have valid := K.run_valid w
  rw [split] at valid
  have e := K.coord_add w x
  rw [split,K.drift_append,safe.drift valid.split.1 late,valid.split.2.drift_zero early,
    Nat.add_zero] at e
  exact e

theorem Panel.Actual.date_le (act : U.Actual y) (split : K.runs w=l++r) (mem : U.run∈l) :
    U.date≤(K.next w .first l).out := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  rw [List.append_assoc] at split
  have h := act.from_head split
  have valid := K.run_valid w
  rw [split] at valid
  rw [Control.next_append]
  have v : K.Valid w (K.next w .first a) (U.run::b) := valid.split.2.split.1
  rw [←h.fromPrior] at v ⊢
  exact v.rest.increasing

theorem Panel.Actual.early (act : U.Actual y) (split : K.runs w=l++r)
    (safe : SameEnd R l n) (mem : U.run∈l)
    (reach : n<U.stop+K.loss w .first l) :
    n<U.date ∧ U.stop+K.loss w .first l=U.date := by
  have later := act.date_le split mem
  have := act.coords
  have := Control.coord_prefix safe split
  have past : n<U.date := by
    apply Nat.lt_of_not_ge
    intro short
    have := K.coord_mono w short
    omega
  have := Control.coord_early safe split (Nat.le_of_lt past) later
  omega

theorem Panel.Actual.no_explicit_left (act : U.Actual y) (split : K.runs w=l++r)
    (safe : SameEnd R l n) (mem : U.run∈l)
    (reach : n<x+K.loss w .first l) :
    ¬U.Explicit x := by
  intro mark
  have := mark.range
  have := (act.early split safe mem (by omega)).1
  have right : U.date≤U.run.stop R := U.ok.early.2.2.2
  exact Nat.not_le_of_gt (safe _ mem (by omega)) mark.long

theorem Panel.Actual.no_explicit_right (act : U.Actual y)
    (safe : Unchanged R r n₂) (mem : U.run∈r)
    (reach : x<K.coord w n₂) :
    ¬U.Explicit x := by
  intro mark
  have := mark.range
  have := act.coords
  have start : U.run.start R≤U.first := U.aligned.1.bounds.1
  by_cases e : U.run.start R<n₂
  · exact Nat.not_le_of_gt (safe _ mem e) mark.long
  have := K.coord_mono w (show n₂≤U.first by omega)
  omega

end
end GSH.Mixed.Geom
