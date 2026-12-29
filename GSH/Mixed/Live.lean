module

public import GSH.Mixed.SlotGap

@[expose] public section

/-!
A live site of one completion is also live on every other
completion with the same structural prefix. The only possible
shorter bound comes from a hard. Such a site would lie in the
long void after the hard stop and before the last output.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

namespace Almanac
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}


def Final (F : Almanac T R s C L D) := ∀ t, F.stop t=lastBound s L t

theorem canonical_final (w : Wide s g.d L) (ha : Listed α) (hm : Listed M)
    (hd : Listed D) (P : Tiling s) (T : Action α M V) (R : Raw α g) (C : Code α M) :
    (canonical T R C w ha hm hd P).Final := fun _ => rfl

theorem Final.available (hard : F.Final) (wf : WellFormed L t) (le : i≤headAt t)
    (site : (F.line t).site i) :
    i<(F.line t).bound := by
  change i<F.stop t
  rw [hard]
  by_cases yes : ∃ u f, Closes L t u f
  · obtain ⟨u,f,e⟩ := yes
    rw [lastBound.last e s]
    apply Nat.lt_of_not_ge
    intro h
    have held : Installed (F.actual t wf) u f [] :=
      ⟨by rw [List.append_nil];exact e.ending,Kind.active e.hard,e.valid⟩
    have l : headAt t=endAt u f := by
      rw [e.ending,head_advance]
      simp [headAt,endAt]
    exact held.void h (Nat.lt_of_le_of_lt (Nat.le_trans le (Nat.le_of_eq l)) held.slot_before.2.2) site
  rw [lastBound.whole _ yes]
  exact Nat.lt_succ_of_le le

def extended (F : Almanac T R s C L D) (t : Tape α M D g.d) (ok : WellFormed L t) :
    Timeline T R s C L D :=
  Timeline.make F.P (F.o t) T R C t (headAt t+1) (Nat.le_refl _) ok F.space

theorem same_site (F : Almanac T R s C L D) (wf : WellFormed L t) (wf' : WellFormed L u)
    (past : SamePast t u q) (a : (F.line t).site q) :
    (F.line u).site q :=
  Timeline.current (A:=F.extended t wf) (B:=F.extended u wf')
    (P:=F.P) (o:=F.o t) (o':=F.o u) past
    (Nat.lt_succ_of_le past.lengths.1) (Nat.lt_succ_of_le past.lengths.2) rfl rfl a

theorem Final.shared (hard : F.Final) (wf : WellFormed L t) (wf' : WellFormed L u)
    (past : SamePast t u q) (a : Alive (F.line t) q) :
    (F.line t).Exposed (F.line u) q := by
  have s := F.same_site wf wf' past a.2
  exact Timeline.exposed (A:=F.actual t wf) (B:=F.actual u wf')
    (P:=F.P) (o:=F.o t) (o':=F.o u) past a.1
    (hard.available wf' past.lengths.2 s) rfl rfl a.2

end Almanac
end
end GSH.Mixed.Cold
