module

public import GSH.Mixed.Geom.ReadPlan

@[expose] public section

/-! Run lists in an inspected strip. Ordering by the raw
left endpoint recovers the exact enumeration. -/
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

variable {G H : Run α} {d k h : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}

theorem Run.Before.sequence (left : l.Pairwise Run.Before) (right : r.Pairwise Run.Before)
    (same : ∀ F, F∈l ↔ F∈r) : l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons F r => have := (same F).mpr List.mem_cons_self;contradiction
  | cons F l ih =>
    cases r with
    | nil => have := (same F).mp List.mem_cons_self;contradiction
    | cons G r =>
      obtain ⟨earlier,ls⟩ := List.pairwise_cons.mp left
      obtain ⟨later,rs⟩ := List.pairwise_cons.mp right
      have eq : F=G := by
        apply Classical.byContradiction
        intro ne
        have a := later F ((List.mem_cons.mp ((same F).mp List.mem_cons_self)).resolve_left ne)
        have b := earlier G ((List.mem_cons.mp ((same G).mpr List.mem_cons_self)).resolve_left
          (Ne.symm ne))
        exact a.asymmetric b
      subst G
      congr 1
      apply ih ls rs
      intro H
      by_cases e : H=F
      · subst H
        exact iff_of_false (fun h => irrefl F (earlier _ h)) (fun h => irrefl F (later _ h))
      simpa [e] using same H

theorem Control.earlier_iff (split : K.runs w=l++F::r) :
    G∈l ↔ G.Yes R w (2*K.pre) ∧ G.Before F := by
  have pair := K.runs_sorted w
  rw [split] at pair
  rw [←K.mem_runs,split]
  exact ⟨fun mem => ⟨List.mem_append_left _ mem,
    (List.pairwise_append.mp pair).2.2 G mem _ (by simp)⟩,
    fun h => Run.Before.ordered pair h.1 h.2⟩

theorem Control.beside (split : K.runs w=l++F::r) (mem : G∈l) :
    G.Yes R w (2*K.pre) ∧ G.hi<F.lo+2*g.d ∧ G.stop R<F.lo+2*g.d := by
  obtain ⟨prev,ord⟩ := Control.earlier_iff split |>.mp mem
  have := g.positive
  have := K.wide
  have now := (K.mem_runs w).mp (show F∈K.runs w by rw [split];simp)
  have edge := prev.ordered now (by omega) ord
  exact ⟨prev,edge,Nat.lt_of_le_of_lt (prev.inner (by omega)).1 edge⟩

namespace Fragment
variable {q' : List (Run α)}
variable (u : Fragment R w w' 0 b)
include u

theorem before_iff (left : K.runs w=l++F::r) (right : K.runs w'=m++G::q')
    (aligned : F.lo=G.lo) (room : F.lo+2*g.d≤b) : l=m := by
  have source := K.runs_sorted w
  have target := K.runs_sorted w'
  rw [left] at source
  rw [right] at target
  apply Run.Before.sequence (List.pairwise_append.mp source).1
    (List.pairwise_append.mp target).1
  intro H
  constructor
  · intro mem
    have e := Control.beside left mem
    have earlier := ((Control.earlier_iff left).mp mem).2
    exact (Control.earlier_iff right).mpr ⟨u.yes e.1 (.inl rfl) (by omega),by
      unfold Run.Before at *
      omega⟩
  intro mem
  have e := Control.beside right mem
  have earlier := ((Control.earlier_iff right).mp mem).2
  exact (Control.earlier_iff left).mpr ⟨u.symm.yes e.1 (.inl rfl) (by omega),by
    unfold Run.Before at *
    omega⟩

end Fragment
end
end GSH.Mixed.Geom
