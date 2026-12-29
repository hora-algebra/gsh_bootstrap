module

public import GSH.Mixed.Geom.TrialLow
public import GSH.Mixed.Geom.OriginSlots
public import GSH.Strip.Contact

@[expose] public section

/-! A distant strip hit cannot traverse the protected
high interval: that would require too many aligned copies
in the actual literal right. -/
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


theorem departure_low (dep : Survey.Departure T R t i d q r) (pos : 0<q) (small : q≤g.d) :
    Low g.d ((i+d:Nat):Int) r (line R.letter (letters t)) := by
  have local' : Local ((i+d:Nat):Int) r q (line R.letter (letters t)) := by
    intro x lo hi
    have e := congrArg Prod.fst (dep.period x.toNat (by omega) (by omega))
    change (signal T R.letter t (x.toNat+q)).1=(signal T R.letter t x.toNat).1 at e
    rw [signal_label,signal_label,Int.natCast_add,Int.toNat_of_nonneg (by omega)] at e
    exact e
  obtain ⟨f,per,eq⟩ := extend (by omega) local'
  exact ⟨q,f,by omega,by omega,per,eq⟩

theorem far_inside (fixed : Straight K w b n₂) (text : t=K.project w T y)
    (bare : Bare R w b n₂ k) (room : b+d+k*g.d+20*g.d≤n₂)
    (early : i≤K.coord w b) (dep : Survey.Departure T R t i d q r)
    (pos : 0<q) (small : q≤g.d) :
    r+4*g.d≤K.coord w n₂ := by
  apply Nat.le_of_not_gt
  intro far
  have := fixed.fix (b+d) (by omega) (by omega)
  have := fixed.fix (n₂-4*g.d) (by omega) (by omega)
  have := fixed.fix n₂ (by omega) (by omega)
  exact bare.no_low (i:=b+d) (j:=n₂-4*g.d) (by omega) (by omega)
    fixed.live (by omega) (fixed.move_low text (by omega) (by omega)
      (restrict (departure_low dep pos small) (by omega) (by omega)))

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ i)
include h

theorem mark_window (start : K.coord w b+n<i+a)
    (guard : Bare R w b n₂ k) (room : b+d+k*g.d+20*g.d≤n₂)
    (localRoom : b+len+4*g.d≤n₂)
    (present : Strip.Present W A.text i len d r step) :
    r≤K.coord w b ∧ K.coord w b≤r+seamMargin K := by
  have := h.endAt
  have := h.high.long
  have := h.high.straight.fix n₂ (by omega) (Nat.le_refl _)
  rcases present with ⟨lo,hi,_,mark⟩|⟨_,q,pos,small,far⟩
  · exact h.high.confines h.before h.after h.text (by omega) (by omega) mark.1
  have := far.dep.size
  have span := far_inside h.high.straight h.text guard room h.endAt far.dep pos small
  exact h.high.confines h.before h.after h.text (by omega) span far.mark

end HighOrigin
end
end GSH.Mixed.Geom
