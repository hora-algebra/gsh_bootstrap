module

public import GSH.Mixed.Geom.MateSlot

@[expose] public section

/-! A literal approach to a V, either beginning immediately
or over a preceding clean low interval. The first two-search
ordinary step reaches at least the V's own post or the stop. -/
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
open GSH.Recall
variable {f f' : Frame α M D g.d} {u' v' : Tape α M D g.d} {r a b c n : Nat}

def Approach (A : Timeline T R s C L D) (j z : Nat) :=
  z≤j+200*s.R ∨
    ∃ a b, a≤j+200*s.R ∧ z≤b+s.R ∧ GSH.Sites.Low s A.observed a b

structure Ramp (A : Timeline T R s C L D) (j : Nat) (u : Tape α M D g.d)
    (f : Frame α M D g.d) (v : Tape α M D g.d) : Prop where
  arrives : Installed A u f v
  site : A.line.site j
  live : j<A.stop
  reach : j≤endAt u f
  earlier : ∀ i : Nat, Active A.text i → i<endAt u f → i≤j+s.δ
  calm : Approach A j (headAt u)

namespace Ramp
variable (h : Ramp A j u f v)
include h

theorem early : j<headAt u+1+s.δ+10*s.R := by
  have := h.arrives.geometry
  have := h.reach
  have := A.space.facts
  apply Nat.lt_of_not_ge
  intro bad
  exact A.ends.before A.signals h.arrives.center h.arrives.low bad
    (show j<post s u f v by omega) ((A.site _).mp h.site)

theorem boundary : j<halt s u f ∧ j<slot s u f ∧ j<post s u f v := by
  have := h.early
  have := h.arrives.geometry
  omega

theorem probe (liveProbe : A.line.probe j<A.stop) :
    headAt u+s.δ≤A.line.probe j+11*s.R := by
  have pick : IsFirst A.line.site A.stop (A.line.theta j) (A.line.probe j) := search _ _ _
  have := pick.lower
  have := A.threshold j
  have := A.space.facts
  rcases h.calm with close|⟨a,b,small,reach,low⟩
  · omega
  apply Nat.le_of_not_gt
  intro early
  exact A.vacant low (by omega) (by omega) liveProbe (pick.yes liveProbe)

theorem ordinary : min (post s u f v) A.stop≤A.line.ordinary j := by
  apply Nat.le_of_not_gt
  intro early
  have last : IsFirst A.line.site A.stop (A.line.probe j+5*s.δ) (A.line.ordinary j) :=
    search _ _ _
  have := last.lower
  have := h.probe (by omega)
  have := A.space.facts
  have := A.space.large
  exact A.ends.before A.signals h.arrives.center h.arrives.low (by omega)
    (show A.line.ordinary j<post s u f v by omega)
    ((A.site _).mp (last.yes (by omega)))

theorem no_slot (other : Installed A u' f' v') (earlier : slot s u' f'<slot s u f) :
    slot s u' f'<j := by
  have := h.arrives.geometry
  have := other.geometry
  have := A.space.facts
  have := h.earlier (endAt u' f') (other.output.active other.active) (by omega)
  omega

end Ramp
end
end GSH.Mixed.Geom
