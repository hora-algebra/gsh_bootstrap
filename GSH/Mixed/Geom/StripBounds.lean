module

public import GSH.Mixed.Geom.StripExact

@[expose] public section

/-! Convenience implications for ordinary positions and
positive displacements under the high time scales. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior}
  {i j x z a b c n n₂ d k r len q : Nat}
  {y : Run α → Prior → D} {P : Pins K}
  {W : Cold.Almanac T R s C L D} {step : Int}

open Tape GSH.Mix.Runs


theorem MarkMotion.shifted (mass : seamMargin K≤s.R) (span : d≤s.R)
    (long : 500*(s.R:Int)≤step) (position : i+step≤(K.coord w b:Int))
    (motion : Shifted P w a F) (onset : F.lo+K.coord w b≤i+d+a) (len : Nat) :
    MarkMotion s P w a b i len d step :=
  .inr ⟨span,by omega,by omega,F,motion,onset⟩

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ i)
include h

theorem strip_bound : s.R≤g.base := by
  have := A.space.large
  have := A.space.long
  have := h.fit
  omega

theorem strip (start : K.coord w b+n<i+a)
    (band : Trial.EastBand P w b) (endAt : n₂=b+Trial.reach g)
    (offset : d≤s.R) (small : len≤s.R) (W : Cold.Almanac T R s C L D) (step : Int) :
    (∀ r, ¬ Strip.Present W A.text i len d r step) ∨
      ∃ r, Strip.Present W A.text i len d r step ∧ r≤K.coord w b ∧ K.coord w b≤r+seamMargin K := by
  by_cases hit : ∃ r, Strip.Present W A.text i len d r step
  · obtain ⟨r,present⟩ := hit
    exact .inr ⟨r,present,h.trial_mark_window start band endAt
      (Nat.le_trans offset h.strip_bound) (Nat.le_trans small h.strip_bound) present⟩
  exact .inl (not_exists.mp hit)

theorem no_mark (start : K.coord w b+n<i+a) (margin : i+seamMargin K≤K.coord w b)
    (motion : MarkMotion s P w a b i len d step)
    (absent : ∀ r, ¬Strip.Present W A.text i len d r step) :
    ∀ r, r≤K.coord w b → K.coord w b≤r+seamMargin K →
      (observed T R A.text r).2=none := by
  intro r lo hi
  apply Classical.byContradiction
  intro mark
  obtain ⟨j,present,_⟩ := h.window_present W start margin motion ⟨r,lo,hi,mark⟩
  exact absent j present

end HighOrigin
end
end GSH.Mixed.Geom
