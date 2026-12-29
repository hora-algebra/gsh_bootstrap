module

public import GSH.Mixed.Geom.Installed

@[expose] public section

/-! Slots, hard stops, compulsory posts, and clock separation
of successive nonempty outputs. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {x b c z i p q : Nat}
  {u v u' v' : Tape α M D g.d} {f f' : Frame α M D g.d}

def halt (s : GSH.Sites.Scale) (u : Tape α M D d) (f : Frame α M D d) :=
  headAt u + 100*s.δ - f.startTrim.val

def slot (s : GSH.Sites.Scale) (u : Tape α M D d) (f : Frame α M D d) :=
  endAt u f - 100*s.δ

def post (s : GSH.Sites.Scale) (u : Tape α M D d) (f : Frame α M D d)
    (v : Tape α M D d) := GSH.Sites.place s (atCenter u f v)

namespace Installed
variable (h : Installed A u f v)
include h

theorem geometry : headAt u+1+s.δ+10*s.R ≤ halt s u f ∧
    halt s u f + 700*s.δ ≤ slot s u f ∧ slot s u f+100*s.δ = endAt u f ∧
    endAt u f+s.δ ≤ post s u f v ∧ post s u f v ≤ endAt u f+2*s.δ := by
  have := h.wide
  have := A.space.facts
  have := A.space.long
  have := A.space.large
  have := center_bounds u f v
  have := f.startTrim.isLt
  unfold halt slot post GSH.Sites.place
  omega

theorem post_site : A.line.site (post s u f v) :=
  (A.site _).mpr (Or.inl ⟨_,h.center,rfl⟩)

theorem post_forced (right : f.kind.right) (soft : f.kind.hard=false) :
    A.line.post (post s u f v) :=
  (A.post _).mpr ⟨_,h.compulsory.mpr ⟨right,soft⟩,rfl⟩

theorem void (lo : halt s u f ≤ i) (hi : i < post s u f v) : ¬A.line.site i :=
  fun site => A.ends.before A.signals h.center h.low
    (Nat.le_trans h.geometry.1 lo) hi ((A.site _).mp site)

theorem first (lo : halt s u f ≤ i) (hi : i ≤ post s u f v)
    (live : post s u f v < A.stop) :
    A.line.pick i = post s u f v :=
  A.ends.first_post A.signals h.center h.low (Nat.le_trans h.geometry.1 lo) hi live

theorem first_complete (lo : halt s u f ≤ i) (hi : i ≤ post s u f v) :
    A.line.pick i = min (post s u f v) A.stop := by
  by_cases live : post s u f v < A.stop
  · rw [h.first lo hi live,Nat.min_eq_left (Nat.le_of_lt live)]
  · have searchAt : IsFirst A.line.site A.stop i (A.line.pick i) := search _ _ _
    have := searchAt.lower
    have := searchAt.upper
    by_cases yes : A.line.pick i < A.stop
    · exact (h.void (by omega) (by omega) (searchAt.yes yes)).elim
    · omega

theorem slot_before :
    halt s u f < slot s u f ∧ slot s u f < endAt u f ∧ endAt u f < post s u f v := by
  have := h.geometry
  have := A.space.facts
  omega

theorem start_pick : A.line.pick (slot s u f) = min (post s u f v) A.stop := by
  have := h.slot_before
  exact h.first_complete (by omega) (by omega)

theorem slot_cost : A.cost (min (post s u f v) A.stop) ≤ A.cost (slot s u f)+40*s.δ := by
  rw [←h.start_pick]
  exact A.line.wait_cost _ _

theorem handover (right : f.kind.right) (soft : f.kind.hard=false)
    (live : post s u f v < A.stop) (_old : A.line.site p)
    (earlier : p < post s u f v) (later : slot s u f ≤ A.line.next p) :
    A.line.next p = post s u f v := by
  have cap : A.line.next p ≤ post s u f v :=
    A.line.must live (h.post_forced right soft) p earlier
  have atLanding := A.line.next_site (Nat.lt_of_le_of_lt cap live)
  have := h.slot_before
  apply Nat.le_antisymm cap
  exact Nat.le_of_not_lt (fun early => h.void (by omega) early atLanding)

theorem ordered (k : Installed A u' f' v') (early : endAt u f < endAt u' f') :
    post s u f v < slot s u' f' := by
  have := h.geometry
  have := k.geometry
  have := h.output.apart k.output A.syntax_ok h.active k.active (by omega)
  have := A.space.long
  have := A.space.facts
  omega

theorem cost_gap (k : Installed A u' f' v') (early : endAt u f < endAt u' f')
    (live : slot s u' f' < A.stop) :
    A.cost (slot s u f) + 40*s.δ ≤ A.cost (slot s u' f') := by
  have later := h.ordered k early
  have livePost := Nat.lt_trans later live
  have := h.geometry
  have temp : A.cost (slot s u f)+40*s.δ ≤ A.cost (post s u f v) :=
    A.line.slope _ livePost h.post_site (by omega) (Nat.le_refl _)
  exact Nat.le_trans temp (A.cost_mono (Nat.le_of_lt later))

theorem strip (reach : headAt u+1 ≤ i+108*s.δ) :
    GSH.Sites.EndStrip A.ends i (atCenter u f v) :=
  ⟨h.center,_,reach,h.low⟩

theorem own_strip : GSH.Sites.EndStrip A.ends (slot s u f) (atCenter u f v) :=
  h.strip (by have := h.geometry; omega)

end Installed
end
end GSH.Mixed.Geom
