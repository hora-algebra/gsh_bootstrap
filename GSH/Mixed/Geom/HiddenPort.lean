module

public import GSH.Mixed.Geom.TwinPanel
public import GSH.Mixed.Geom.Guarded

@[expose] public section

/-! An active panel whose first raw gap is invisible
still gives an ordinary center. The raw guard also
confines its only possible compulsory insertion. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}


namespace LitSuffix
variable (h : LitSuffix T K w a y t)
include h

theorem hidden (act : U.Actual y) (early : U.run.lo≤a) :
    U.date≤a+curb g ∧ U.edge≤a+4*g.d := by
  have top := h.bank.stop U.run U.ok.run early
  have horiz := allowances g
  have := g.positive
  have := U.advance
  have := U.ok.run.offset
  have := U.ok.run.small
  have := U.enter
  have := U.frame.startTrim.isLt
  have := U.leave
  have := U.ok.inner
  have := U.length
  have first : U.first≤a+4*g.d := by omega
  refine ⟨by omega,?_⟩
  by_cases before : U.edge≤a
  · omega
  have e := h.light.1.fix U.edge (by omega) (by omega)
  have := act.coords
  by_cases low : U.first≤a
  · have := (K.coord_mono w low).1
    omega
  have := h.light.1.fix U.first (by omega) (by omega)
  omega

theorem hidden_stop (act : U.Actual y) (early : U.run.lo≤a)
    (later : K.coord w a<U.stop) :
    U.date+K.coord w a=a+U.stop ∧ U.stop≤K.coord w a+curb g := by
  have := (h.hidden act early).1
  have := act.coords
  have := allowances g
  have low : a<U.date := by
    apply Nat.lt_of_not_ge
    intro near
    have := (K.coord_mono w near).1
    omega
  have := h.light.1.fix U.date (by omega) (by omega)
  omega

end LitSuffix

theorem LitSuffix.covered (h : LitSuffix T K w a y A.text)
    (phase : OffsetCovariant R)
    (size : L≤80*g.base) (late : 110*s.R≤i)
    (hit : broken T R s A.text (K.coord w a+i))
    {Y : Panel K w T A.text} {Z : Port A.text (K.coord w a+i)}
    (act : Y.Actual y) (seen : Recorded (A:=A) Y Z) (early : Y.run.lo≤a) :
    Covered A (K.coord w a) i Z := by
  have := A.space.facts
  have := Z.lower
  have := Z.upper
  have := seen.atStop
  obtain ⟨loc,limit⟩ := h.hidden_stop act early (by omega)
  have := K.scales
  have := allowances g
  exact seen.guarded phase hit size act h.bank.bare (by omega) late (by omega) loc
    (fun _ => by have := h.hidden act early;omega)

end
end GSH.Mixed.Geom
