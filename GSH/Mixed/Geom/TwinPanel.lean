module

public import GSH.Mixed.Geom.SameFuture

@[expose] public section

/-! The genuine output and nominal addresses of each strict
panel are determined by the right. Only its first physical
input gap can depend on the missing prefix. -/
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


structure TwinPanel (U : Panel K w T t) (U' : Panel K w' T t') (a b : Nat) : Prop where
  firm : Firm K w w' a b U.run U'.run
  bits : U.frame.kind=U'.frame.kind
  data : U.data=U'.data
  endTrim : U.frame.endTrim=U'.frame.endTrim
  rest : U.rest=U'.rest
  date : U.date+b=U'.date+a
  erased : U.erased=U'.erased
  stop : U.stop+K.coord w' b=U'.stop+K.coord w a

namespace TwinPanel
variable (h : TwinPanel U U' a b)
include h

theorem symm : TwinPanel U' U b a :=
  ⟨h.firm.symm,h.bits.symm,h.data.symm,h.endTrim.symm,h.rest.symm,h.date.symm,h.erased.symm,
    h.stop.symm⟩

theorem right : U.nominalStop+K.coord w' b=U'.nominalStop+K.coord w a := by
  have := h.stop
  unfold Panel.nominalStop
  rw [h.endTrim]
  omega

theorem left : U.nominalStart+K.coord w' b=U'.nominalStart+K.coord w a := by
  have width := U.width
  rw [h.firm.count,h.firm.period,h.erased,←U'.width] at width
  have := h.right
  omega

theorem phase : U.frame.phase=U'.frame.phase := h.firm.phase

theorem last : U.last+K.coord w' b=U'.last+K.coord w a := by
  have := h.firm.pair.right
  have := h.date
  have := U.point
  have := U'.point
  have := h.stop
  omega

end TwinPanel

namespace TwinSuffix
variable (h : TwinSuffix T K w w' a b y y' t t')
include h

theorem panel (left : U.Actual y) (right : U'.Actual y')
    (firm : Firm K w w' a b U.run U'.run) : TwinPanel U U' a b := by
  obtain ⟨date,gone⟩ := h.opposite.result firm left right
  have rest := h.opposite.rest firm left right h.data
  obtain ⟨_,_,l⟩ := left
  obtain ⟨_,_,r⟩ := right
  refine ⟨firm,by rw [U.bits.1,U'.bits.1,firm.count],
    by rw [l.recorded,r.recorded,h.data _ _ firm],?_,rest,date,gone,?_⟩
  · apply Fin.ext
    have := U.leave
    have := U'.leave
    have := firm.stop
    omega
  have totals := h.lengths
  have former : headAt t=U.stop+headAt U.rest := by
    refine (congrArg headAt U.text).trans ?_
    rw [headAt,letters_append,List.length_append]
    exact congrArg (· + headAt U.rest) U.prefix_size
  have latter : headAt t'=U'.stop+headAt U'.rest := by
    refine (congrArg headAt U'.text).trans ?_
    rw [headAt,letters_append,List.length_append]
    exact congrArg (· + headAt U'.rest) U'.prefix_size
  rw [rest] at former
  omega

theorem panels (left : U.Actual y) (strict : a<U.run.lo) :
    ∃ Z : Panel K w' T t', Z.Actual y' ∧ TwinPanel U Z a b := by
  obtain ⟨Z,act,f⟩ := h.match_panel strict
  exact ⟨Z,act,h.panel left act f⟩

end TwinSuffix
end
end GSH.Mixed.Geom
