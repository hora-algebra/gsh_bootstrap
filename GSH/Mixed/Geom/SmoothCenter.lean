module

public import GSH.Mixed.Geom.SmoothPort

@[expose] public section

/-! Prefix locality of the actual center policy, including
the next-delimiter truncation and the long-period deletion case. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i : Nat}

namespace Smooth
variable (past : Smooth R.letter u v x)
include past

theorem observed (T : Action α M V) (early : i+10*g.d < x) :
    Tape.observed T R u i = Tape.observed T R v i :=
  past.signal_eq T early

theorem back (T : Action α M V) (s : GSH.Sites.Scale) (early : b+10*g.d<x) :
    Back (Tape.observed T R u) b (Tape.observed T R v) b (100*s.R) :=
  fun _ _ => past.observed T (by omega)

theorem broken (T : Action α M V) (s : GSH.Sites.Scale) (early : b+10*g.d<x)
    (a : Tape.broken T R s u b) : Tape.broken T R s v b := by
  have := past.lengths
  exact ⟨by omega,(past.back T s early).here a.2 a.2.gap.wide⟩

variable (a : WellFormed L u) (bOk : WellFormed L v) (size : Wide s g.d L)
include a bOk size

theorem adjust (early : b+10*g.d<x) (hit : Tape.broken T R s u b) :
    Tape.adjust T R s u b = Tape.adjust T R s v b := by
  by_cases active : Nonempty (Port u b)
  · obtain ⟨A⟩ := active
    obtain ⟨B,_,_,_,same,_⟩ := past.port (by omega) A
    rw [A.adjust_eq a size.facts.2.2.2.1,B.adjust_eq bOk size.facts.2.2.2.1,same]
  · have no : ¬Nonempty (Port v b) := by
      rintro ⟨B⟩
      exact active ⟨(past.symm.port (by omega) B).choose⟩
    rw [hit.ordinary active,(past.broken _ _ early hit).ordinary no,
      (past.back T s early).ordinary hit.2 hit.2.gap.wide size.align]

theorem center (T : Action α M V) (early : c+4*s.R ≤ x)
    (h : Tape.center T R s u c) : Tape.center T R s v c := by
  obtain ⟨b,hit,rfl⟩ := h
  have := adjust_close T R s u b
  have := size.facts
  exact ⟨b,past.broken _ _ (by omega) hit,(past.adjust a bOk size (by omega) hit).symm⟩

theorem compulsory (T : Action α M V) (early : c+4*s.R ≤ x)
    (h : Tape.compulsory T R s u c) : Tape.compulsory T R s v c := by
  obtain ⟨b,hit,rfl,p,yes⟩ := h
  have := adjust_close T R s u b
  have := size.facts
  obtain ⟨q,_,_,_,_,same⟩ := past.port (by omega) p
  exact ⟨b,past.broken _ _ (by omega) hit,(past.adjust a bOk size (by omega) hit).symm,
    q,same.mp yes⟩

end Smooth
end
end GSH.Mixed.Geom.Tape
