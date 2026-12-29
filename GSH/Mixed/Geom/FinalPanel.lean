module

public import GSH.Mixed.Geom.ReceiverFields

@[expose] public section

/-! A final hard seal is necessarily on a visible, strictly
future support, if the word has a genuine high right arm. -/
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


open Cold
variable {u : Tape α M D g.d} {f : Frame α M D g.d}

theorem LitSuffix.seal (h : LitSuffix T K w a y t)
    (closes : Closes L t u f) :
    ∃ U : Panel K w T t, U.Actual y ∧ U.frame.kind.hard ∧ U.rest=[] ∧ a<U.run.lo := by
  have endAt' : t=u++f.emit++[] := by rw [List.append_nil];exact closes.ending
  obtain ⟨U,act,_,bits,_,_,rest⟩ := Panel.at_out h.text (finish_here endAt')
  refine ⟨U,act,by rw [←bits];exact closes.hard,rest.symm,?_⟩
  have e : headAt t=U.stop := by
    rw [congrArg headAt U.text,←rest,List.append_nil]
    exact U.prefix_size
  have := h.live
  have := g.positive
  have := allowances g
  apply Nat.lt_of_not_ge
  intro early
  have := h.hidden_stop act early (by omega)
  omega

theorem Panel.closes (size : L≤80*g.base) (active : U.frame.kind.hard) (tail : U.rest=[]) :
    Closes L t U.left U.frame :=
  ⟨U.text.trans (by rw [tail,List.append_nil];rfl),U.ready.shorter size,active⟩

theorem Panel.at_halt (small : L≤80*g.base) (active : U.frame.kind.hard)
    (tail : U.rest=[]) (space : Wide s g.d L) :
    (lastBound s L t:Int)=U.nominalStart+100*s.δ := by
  rw [lastBound.last (Panel.closes small active tail)]
  have := U.frame.startTrim.isLt
  have := space.facts
  have := space.large
  unfold Panel.nominalStart Panel.start halt
  omega

theorem LitSuffix.available (h : LitSuffix T K w a y t) (size : L≤80*g.base)
    (space : Wide s g.d L) : K.coord w a≤lastBound s L t := by
  by_cases closes : ∃ u f, Closes L t u f
  · obtain ⟨u,f,k⟩ := closes
    obtain ⟨U,act,hard,tail,hi⟩ := h.seal k
    have := Panel.at_halt size hard tail space
    have low : a≤U.first := by have := U.enter;have := U.ok.run.offset;omega
    have e := (K.coord_mono w low).1
    rw [act.coords.1] at e
    have := U.frame.startTrim.isLt
    have := space.facts
    have := space.large
    unfold Panel.nominalStart at *
    omega
  rw [lastBound.whole _ closes]
  have := h.live
  omega

namespace TwinSuffix
variable (h : TwinSuffix T K w w' a b y y' t t')
include h

theorem stop_hard (size : L≤80*g.base) (space : Wide s g.d L)
    (closes : Closes L t u f) :
    lastBound s L t+K.coord w' b=lastBound s L t'+K.coord w a := by
  obtain ⟨U,act,hard,tail,hi⟩ := h.left.seal closes
  obtain ⟨V,_,q⟩ := h.panels act hi
  have := Panel.at_halt size hard tail space
  have p := Panel.at_halt (U:=V) size (by rw [←q.bits];exact hard)
    (by rw [←q.rest];exact tail) space
  have := q.left
  omega

theorem stop_final (size : L≤80*g.base) (space : Wide s g.d L) :
    lastBound s L t+K.coord w' b=lastBound s L t'+K.coord w a := by
  by_cases hard : ∃ u f, Closes L t u f
  · obtain ⟨u,f,k⟩ := hard
    exact h.stop_hard size space k
  by_cases hard' : ∃ u f, Closes L t' u f
  · obtain ⟨u,f,k⟩ := hard'
    exact (h.symm.stop_hard size space k).symm
  rw [lastBound.whole _ hard,lastBound.whole _ hard']
  have := h.lengths
  omega

end TwinSuffix
end
end GSH.Mixed.Geom
