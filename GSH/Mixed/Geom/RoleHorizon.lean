module

public import GSH.Mixed.Geom.RecordPair
public import GSH.Boundary.Follows

@[expose] public section

/-! A high site cannot lie after an active slot and at or before
its original output. Thus an active output later than a high
site belongs to the strict suffix or the central support. -/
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
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ j)
include h

theorem slot_old (act : U₀.frame.kind≠.passive) (lo : slot s U₀.left U₀.frame≤j) :
    U₀.stop+s.δ≤j := by
  have d := U₀.installed (A:=A) rfl h.fit act
  have := d.geometry
  have late := Nat.le_of_not_gt (fun e => d.void (i:=j) (by omega) e h.site)
  unfold Panel.stop
  omega

theorem output_old (act : U₀.Actual y) (active : U₀.frame.kind≠.passive)
    (early : U₀.run.hi<a) : U₀.stop+s.δ≤j :=
  h.slot_old active (Nat.le_of_lt (h.early_slot act active early))

theorem output_new (act : U₀.Actual y) (active : U₀.frame.kind≠.passive)
    (late : b<U₀.run.lo) : K.coord w b+L<U₀.stop := by
  have := (h.east act active late).1
  have := U₀.geometry
  have := Panel.long active
  have := h.fit
  omega

theorem postsite (act : U₀.Actual y) (active : U₀.frame.kind≠.passive)
    (current : j≤U₀.stop) :
    b<U₀.run.lo ∨ Crossing P U₀ a b := by
  exact (h.classify act active).resolve_left fun old => by
    have := h.output_old act active old
    have := A.space.facts
    omega

theorem exposed (key : Boundary.Key K w a) (act : U₀.Actual y)
    (active : U₀.frame.kind≠.passive) (current : j≤U₀.stop) :
    b<U₀.run.lo := by
  obtain ⟨s,i,align,read,lo,hi⟩ := key
  refine (h.postsite act active current).resolve_right fun across => ?_
  have u := across.central.shifted.support
  have := across.central.shifted.live
  have late : i<U₀.run.lo := Nat.lt_of_not_ge (fun early => u.no_key align early (by omega) read)
  have := u.offset
  have := u.west_short (a:=a) (x:=2*K.pre) (by omega)
  have := across.central.xlow
  omega

end HighOrigin
end
end GSH.Mixed.Geom

