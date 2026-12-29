module

public import GSH.Mixed.Geom.BreakMove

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

def SamePast {d : Nat} (u v : Tape α M D d) (x : Nat) : Prop :=
  ∃ a b c : Tape α M D d, u=a++b ∧ v=a++c ∧ x ≤ (letters a).length

namespace SamePast
variable (past : SamePast u v x)
include past

theorem symm : SamePast v u x := by
  obtain ⟨a,b,c,rfl,rfl,h⟩ := past
  exact ⟨a,c,b,rfl,rfl,h⟩

theorem shorter (h : z≤x) : SamePast u v z := by
  obtain ⟨a,b,c,rfl,rfl,long⟩ := past
  exact ⟨a,b,c,rfl,rfl,Nat.le_trans h long⟩

theorem lengths : x ≤ (letters u).length ∧ x ≤ (letters v).length := by
  obtain ⟨a,b,c,rfl,rfl,h⟩ := past
  simp only [letters_append,List.length_append]
  omega

theorem observed (T : Action α M V) (R : Raw α g) (early : i+10*g.d < x) :
    Tape.observed T R u i = Tape.observed T R v i := by
  obtain ⟨a,b,c,rfl,rfl,h⟩ := past
  exact (signal_earlier T R.letter b (by omega)).trans (signal_earlier T _ c (by omega)).symm

theorem back (T : Action α M V) (R : Raw α g) (s : GSH.Sites.Scale) (early : b+10*g.d<x) :
    Back (Tape.observed T R u) b (Tape.observed T R v) b (100*s.R) :=
  fun _ _ => past.observed T R (by omega)

theorem broken (T : Action α M V) (R : Raw α g) (s : GSH.Sites.Scale) (early : b+10*g.d<x)
    (a : Tape.broken T R s u b) : Tape.broken T R s v b := by
  have := past.lengths
  exact ⟨by omega,(past.back T R s early).here a.2 a.2.gap.wide⟩

theorem port (early : b+3*g.d<x) (A : Port u b) :
    ∃ B : Port v b, A.x=B.x ∧ A.k=B.k ∧ A.j=B.j ∧ A.place=B.place ∧ (A.forced ↔ B.forced) := by
  obtain ⟨a,b,c,rfl,rfl,h⟩ := past
  exact port_earlier A c (by omega)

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
    rw [hit.ordinary active,(past.broken _ _ _ early hit).ordinary no,
      (past.back T R s early).ordinary hit.2 hit.2.gap.wide size.align]

theorem center (T : Action α M V) (R : Raw α g) (early : c+4*s.R ≤ x)
    (h : Tape.center T R s u c) : Tape.center T R s v c := by
  obtain ⟨b,hit,rfl⟩ := h
  have := adjust_close T R s u b
  have := size.facts
  exact ⟨b,past.broken _ _ _ (by omega) hit,(past.adjust a bOk size (by omega) hit).symm⟩

theorem compulsory (T : Action α M V) (R : Raw α g) (early : c+4*s.R ≤ x)
    (h : Tape.compulsory T R s u c) : Tape.compulsory T R s v c := by
  obtain ⟨b,hit,rfl,p,yes⟩ := h
  have := adjust_close T R s u b
  have := size.facts
  obtain ⟨q,_,_,_,_,same⟩ := past.port (by omega) p
  exact ⟨b,past.broken _ _ _ (by omega) hit,(past.adjust a bOk size (by omega) hit).symm,
    q,same.mp yes⟩

end SamePast
end
end GSH.Mixed.Geom.Tape
