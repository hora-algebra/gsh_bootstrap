module

public import GSH.Mixed.Geom.Adjacent

@[expose] public section

/-! Timing of two adjacent slots and the intervening high sites.
This statement works on formal tapes as well as actual ones,
and also covers any neighboring hard stop. -/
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
variable {u' v' : Tape α M D g.d} {f f' : Frame α M D g.d}

namespace Installed
variable (h : Installed A u f v) (k : Installed A u' f' v')
include h k

theorem adjacent_strip (close : headAt u'≤endAt u f+3*g.d) :
    GSH.Sites.EndStrip A.ends (slot s u f) (atCenter u' f' v') := by
  have := h.geometry
  have := A.space.facts
  have := A.space.large
  exact k.strip (by omega)

theorem adjacent_cost (close : headAt u'≤endAt u f+3*g.d)
    (before : i≤post s u' f' v') :
    A.cost (min i A.stop)≤A.cost (slot s u f)+150*s.δ :=
  (h.adjacent_strip k close).through A.signals before

theorem interleave (close : headAt u'≤endAt u f+3*g.d)
    (site : A.line.site i) (early : slot s u f≤i) (late : i≤slot s u' f') :
    headAt u'+s.δ≤i+10*s.R ∧ i≤headAt u'+s.δ+10*s.R ∧
    headAt u'+1+s.δ/2≤i ∧ i+100*s.δ≤endAt u' f' ∧ i<halt s u' f' := by
  have west := h.geometry
  have east := k.geometry
  have := A.space.facts
  have := A.space.large
  have := A.space.long
  have lo : post s u f v≤i :=
    Nat.le_of_not_gt (fun bad => h.void (by omega) bad site)
  have hi : i<headAt u'+1+s.δ+10*s.R := by
    apply Nat.lt_of_not_ge
    intro bad
    exact A.ends.before A.signals k.center k.low bad
      (show i<post s u' f' v' by omega) ((A.site _).mp site)
  omega

theorem no_intermediate {a b : Tape α M D g.d} {F : Frame α M D g.d}
    (close : headAt u'≤endAt u f+3*g.d) (other : Installed A a F b)
    (early : slot s u f<slot s a F) (late : slot s a F<slot s u' f') : False := by
  have := h.geometry
  have := k.geometry
  have := other.geometry
  have := A.space.facts
  have := A.space.large
  have := A.space.long
  have g₀ := h.output.apart other.output A.syntax_ok h.active other.active (by omega)
  have bound : endAt a F≤headAt u' := by
    apply Nat.le_of_not_gt
    intro inside
    exact before_end k.text inside (by omega) (other.output.active other.active)
  omega

end Installed
end
end GSH.Mixed.Geom
