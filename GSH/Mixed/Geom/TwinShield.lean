module

public import GSH.Mixed.Geom.HiddenPort
public import GSH.Mixed.Geom.SharedSuffix

@[expose] public section

/-! Full suffix comparison for arbitrary actual tapes.
A hidden active endpoint is covered by the ordinary rule;
a visible one agrees in both duration and compulsion. -/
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


namespace TwinSuffix
variable (h : TwinSuffix T K w w' a b y y' A.text A'.text)
include h

theorem answers (size : L≤80*g.base) (i : Nat) (late : 110*s.R≤i)
    (hit : broken T R s A.text (K.coord w a+i)) :
    Answers A A' (K.coord w a) (K.coord w' b) i := by
  intro Z
  obtain ⟨Y,act,seen⟩ := from_actual (A:=A) h.left.text Z
  by_cases early : Y.run.lo≤a
  · exact .inr (h.left.covered h.slide.cov size late hit act seen early)
  obtain ⟨W,_,pair⟩ := h.panels act (by omega)
  have := seen.atStop
  have := pair.stop
  have := Z.lower
  have := Z.upper
  have live : W.frame.kind≠.passive := by rw [←pair.bits];exact seen.active
  let Z' : Port A'.text (K.coord w' b+i) :=
    ⟨W.stop,W.frame.kind,W.frame.endTrim,W.data,W.rest,W.output,live,by omega,by omega⟩
  refine .inl ⟨Z',?_,?_⟩
  · unfold Port.place
    dsimp only [Z']
    rw [seen.offset,pair.endTrim,seen.after,pair.rest]
    omega
  unfold Port.forced
  dsimp only [Z']
  rw [seen.status,pair.bits]

theorem parallel (live : K.coord w a≤A.stop)
    (endAt : A.stop+K.coord w' b=A'.stop+K.coord w a) :
    Parallel A A' (K.coord w a) (K.coord w' b) :=
  ⟨live,by omega,endAt,h.lengths,fun _ _ =>
    h.observed (by have := A.space.facts;omega)⟩

theorem shield (size : L≤80*g.base) (live : K.coord w a≤A.stop)
    (endAt : A.stop+K.coord w' b=A'.stop+K.coord w a) :
    Shield A A' (K.coord w a) (K.coord w' b) :=
  ⟨h.parallel live endAt,h.answers size,h.symm.answers size⟩

end TwinSuffix
end
end GSH.Mixed.Geom
