module

public import GSH.Mixed.Geom.Remote
public import GSH.Mixed.Geom.StripBounds

@[expose] public section

/-! Each legal high right leaves a common literal interval
beyond the furthest uncertain input. It can face a high or
a single active low on the other side. -/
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


structure LitSuffix (T : Action α M V) (K : Control R) (w : Word α) (a : Nat)
    (y : Run α → Prior → D) (t : Tape α M D g.d) : Prop where
  bank : Bank K w a
  text : t=K.project w T y
  light : Sunlit T K w t a (a+shelter g)

theorem Bank.cover (h : Bank K w a) : RightShield R w a (a+shelter g) := by
  have := allowances g
  have := h.wide
  have := K.scales
  exact RightShield.of_bare h.bare (by omega) (by omega) (by omega) (by omega)

theorem HighMeeting.light (h : HighMeeting K w n a b n₂)
    (left : PriorShape P w a) (right : Trial.EastBand P w b)
    (text : t=K.project w T y) : LitSuffix T K w b y t := by
  have east := right.bank.cover.guard
  have wide : HighMeeting K w n a b (b+shelter g) :=
    ⟨h.phase,h.left,h.right,h.placed,h.ordered,h.pads,
      by have := allowances g;unfold curb at this;omega,east.2.1,h.coverL,east.2.2⟩
  exact ⟨right.bank,text,wide.sunlit left right.right text⟩

theorem Group.Sender.light (send : Group.Sender K w B) (right : Trial.EastBand P w b)
    (link : Group.ToHigh K w B b) (text : t=K.project w T y) : LitSuffix T K w b y t :=
  ⟨right.bank,text,send.sunlit right.right link right.bank.cover.guard text⟩

namespace LitSuffix
variable (h : LitSuffix T K w a y t)
include h

theorem fix (hi : i≤shelter g) : K.coord w (a+i)=K.coord w a+i := by
  have := h.light.1.fix (a+i) (by omega) (by omega)
  omega

theorem live : K.coord w a+shelter g≤headAt t := by
  rw [←h.fix (Nat.le_refl _),←Control.coord_last h.text]
  exact (K.coord_mono w h.light.1.live).1

theorem read (lo : 0<i) (hi : i+4*g.d≤shelter g) :
    observed T R t (K.coord w a+i)=(line R.letter w (a+i:Nat),none) := by
  have := g.positive
  apply Prod.ext
  · change (signal T R.letter t _).1=_
    rw [signal_label,←h.fix (by omega)]
    exact (h.light.1.read h.text (x:=a+i) (by omega) (by omega)).2
  exact h.light.2 _ (by omega) (by rw [h.fix (Nat.le_refl _)];omega)

end LitSuffix

structure TwinSuffix (T : Action α M V) (K : Control R) (w w' : Word α) (a b : Nat)
    (y y' : Run α → Prior → D) (t t' : Tape α M D g.d) : Prop where
  left : LitSuffix T K w a y t
  right : LitSuffix T K w' b y' t'
  slide : Slide R w w' a b
  data : Copies K w w' a b y y'

namespace TwinSuffix
variable (h : TwinSuffix T K w w' a b y y' t t')
include h

theorem symm : TwinSuffix T K w' w b a y' y t' t :=
  ⟨h.right,h.left,h.slide.symm,h.data.symm⟩

theorem opposite : Opposite K w w' a b := ⟨h.slide,h.left.bank,h.right.bank⟩

theorem match_panel (strict : a<U.run.lo) :
    ∃ V : Panel K w' T t', V.Actual y' ∧ Firm K w w' a b U.run V.run := by
  obtain ⟨G,pair,g,_⟩ := h.slide.moves U.ok.run strict
  obtain ⟨Y,there,e⟩ := Panel.at_run h.right.text g
  exact ⟨Y,there,h.slide,by rw [e];exact pair,U.ok.run,strict⟩

end TwinSuffix
end
end GSH.Mixed.Geom
