module

public import GSH.Mixed.Geom.StripMove

@[expose] public section

/-! The priority detector is present exactly when the
observed mark window at the genuine contact is nonempty. -/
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


def MarkMotion (s : GSH.Sites.Scale) (P : Pins K) (w : Word α)
    (a b i len d : Nat) (step : Int) : Prop :=
  K.coord w b≤i+len ∨
    (d≤s.R ∧ i+120*s.R+seamMargin K≤K.coord w b ∧
     step+2*(i+(seamMargin K:Int))≤2*(K.coord w b:Int) ∧
     ∃ F, Shifted P w a F ∧ F.lo+K.coord w b≤i+d+a)

def WindowMark (T : Action α M V) (K : Control R) (t : Tape α M D g.d) (c : Nat) :=
  ∃ r, r≤c ∧ c≤r+seamMargin K ∧ (observed T R t r).2≠none

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ i)
include h

theorem window_present (W : Cold.Almanac T R s C L D)
    (start : K.coord w b+n<i+a) (margin : i+seamMargin K≤K.coord w b)
    (motion : MarkMotion s P w a b i len d step)
    (mark : WindowMark T K A.text (K.coord w b)) :
    ∃ r, Strip.Present W A.text i len d r step ∧ r≤K.coord w b ∧ K.coord w b≤r+seamMargin K := by
  obtain ⟨z,lo,hi,hit⟩ := mark
  obtain ⟨r,early,before,first⟩ := first_mark (i:=i) (by omega) hit
  have := h.length
  have := Nat.le_mul_of_pos_right (1502*g.base) g.positive
  have := g.thick
  have bound := h.high.confines h.before h.after h.text
    (by omega) (by omega) first.1
  refine ⟨r,?_,bound⟩
  by_cases near : r≤i+len
  · exact Or.inl ⟨early,near,Nat.le_trans bound.1 h.arrival_size,first⟩
  rcases motion with standard|⟨small,width,stride,F,shifted,onset⟩
  · omega
  have := A.space.facts
  have := shifted.support.small
  exact Or.inr ⟨first.2.inside (Nat.le_refl _) (by omega),F.q,shifted.support.positive,
      shifted.support.small,h.shifted_departure first bound.1 (by omega) shifted onset,
      first.1,h.no_compulsory (by omega) bound.1,by omega⟩

theorem mark_iff (W : Cold.Almanac T R s C L D)
    (start : K.coord w b+n<i+a) (band : Trial.EastBand P w b) (endAt : n₂=b+Trial.reach g)
    (offset : d≤g.base) (small : len≤g.base)
    (margin : i+seamMargin K≤K.coord w b)
    (motion : MarkMotion s P w a b i len d step) :
    (∃ r, Strip.Present W A.text i len d r step) ↔ WindowMark T K A.text (K.coord w b) := by
  constructor
  · rintro ⟨r,present⟩
    obtain ⟨l,h⟩ := h.trial_mark_window start band endAt offset small present
    refine ⟨r,l,h,?_⟩
    rcases present with ⟨_,_,_,e⟩|⟨_,_,_,_,e⟩
    · exact e.1
    exact e.mark
  intro mark
  obtain ⟨r,present,_⟩ := h.window_present W start margin motion mark
  exact ⟨r,present⟩

end HighOrigin
end
end GSH.Mixed.Geom
