module

public import GSH.Mixed.Geom.Corridor

@[expose] public section

/-! Literal indices and silence throughout the protected
part of the high window. All widths here are in letters. -/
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


namespace Corridor
variable (h : Corridor R w a b) (text : t=K.project w T y)
include h text

theorem step (lo : a≤i) (order : i≤j) (hi : j≤b) :
    K.coord w j+i=K.coord w i+j := by
  have := (h.straight text).fix i lo (by omega)
  have := (h.straight text).fix j (by omega) hi
  omega

theorem review (lo : a≤i) (hi : i+n≤b) :
    Review R w (letters t) i (K.coord w i) n := by
  have := h.step text lo (Nat.le_add_right _ _) hi
  have := (K.coord_mono w (Nat.le_trans hi h.1)).1
  rw [Control.coord_last text] at this
  have := h.1
  unfold headAt at *
  refine ⟨by omega,by omega,?_⟩
  intro x z l r e
  have place := h.step text (j:=x.toNat) lo (by omega) (by omega)
  rw [show x=(x.toNat:Int) by omega,show z=(K.coord w x.toNat:Int) by omega]
  exact (h.read text (by omega) (by omega)).2.symm

theorem silent (lo : K.coord w a<i) (hi : i+4*g.d≤K.coord w b) :
    (observed T R t i).2=none := by
  have bound := (K.coord_mono w h.1).1
  rw [Control.coord_last text] at bound
  have := g.positive
  apply Classical.byContradiction
  intro mark
  obtain ⟨U,act,hit⟩ := Panel.marks text (by omega) mark
  rcases hit with explicit|⟨rfl,active,hidden⟩
  · have range := explicit.range
    have coords := act.coords
    have first : U.run.lo<b := by
      apply Nat.lt_of_not_ge
      intro late
      have := U.ok.run.offset
      have := U.enter
      have := (K.coord_mono w (show b≤U.first by omega)).1
      omega
    have last : a<U.run.hi := by
      apply Nat.lt_of_not_ge
      intro early
      have := U.leave
      have := U.ok.inner
      have := (K.coord_mono w (show U.date≤a by omega)).1
      omega
    exact Nat.ne_of_gt explicit.erased (h.zero first last)
  exact (h.straight text).no_bridge text act active lo hi hidden

theorem observed_at (lo : a<i) (hi : i+4*g.d≤b) :
    observed T R t (K.coord w i)=(line R.letter w i,none) := by
  have := g.positive
  have := (h.straight text).fix i (by omega) (by omega)
  have := (h.straight text).fix b (by omega) (by omega)
  apply Prod.ext
  · exact (signal_label T R.letter _ _).trans (h.read text (by omega) (by omega)).2
  exact h.silent text (by omega) (by omega)

end Corridor
end
end GSH.Mixed.Geom
