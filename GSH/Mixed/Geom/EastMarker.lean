module

public import GSH.Mixed.Geom.EastTransfer

@[expose] public section

/-! Exact literal marker transport from the contact itself.
There may be a stamp at the first right letter. It is irrelevant
for this observation. -/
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
variable (h : TwinSuffix T K w w' a b y y' t t')
include h

theorem labels (i : Nat) :
    line R.letter (letters t) (K.coord w a+i:Nat)=
    line R.letter (letters t') (K.coord w' b+i:Nat) := by
  rcases Nat.eq_zero_or_pos i with e|pos
  · rw [e,Nat.add_zero,Nat.add_zero]
    have wide : 0<shelter g := by have := allowances g;have := g.positive;omega
    rw [(h.left.light.1.read h.left.text (x:=a) (Nat.le_refl _) (by omega)).2,
      (h.right.light.1.read h.right.text (x:=b) (Nat.le_refl _) (by omega)).2]
    exact h.slide.letter (by omega) (by omega)
  have eq := congrArg Prod.fst (h.observed pos)
  change (signal T R.letter t _).1=(signal T R.letter t' _).1 at eq
  rwa [signal_label,signal_label] at eq

theorem suffix_line {x : Int} (pos : K.coord w a≤x) :
    line R.letter (letters t) x=
    line R.letter (letters t') (x+((K.coord w' b:Int)-K.coord w a)) := by
  have e := h.labels (x-K.coord w a).toNat
  rwa [show ((K.coord w a+(x-K.coord w a).toNat:Nat):Int)=x by omega,
    show ((K.coord w' b+(x-K.coord w a).toNat:Nat):Int)=x+((K.coord w' b:Int)-K.coord w a)
      by omega] at e

open GSH.Mix.Microscopic GSH.Mixed.Cold
variable {B₀ : GSH.Orbit.Lamp α} {z₁ z₂ : Int}

theorem sees (pos : K.coord w a≤z₁) (mark : Compass.ray B₀ R.letter t z₁) :
    Compass.ray B₀ R.letter t' (z₁+((K.coord w' b:Int)-K.coord w a)) := by
  let q := (K.coord w' b:Int)-K.coord w a
  rw [show z₁+((K.coord w' b:Int)-K.coord w a)=q+z₁ by omega,Compass.ray,←B₀.east]
  apply B₀.future _ _ _ _ mark
  intro i lo _
  unfold GSH.High.shift
  rw [Int.add_comm q]
  exact (h.suffix_line (by omega)).symm

theorem next (pos : K.coord w a≤z₁) (mark : Next (Compass.ray B₀ R.letter t) z₁ z₂) :
    Next (Compass.ray B₀ R.letter t') (z₁+((K.coord w' b:Int)-K.coord w a))
      (z₂+((K.coord w' b:Int)-K.coord w a)) := by
  have := mark.2.1
  refine ⟨h.sees (by omega) mark.1,by omega,?_⟩
  intro i e lo
  have f := h.symm.sees (by omega) e
  have := mark.2.2 _ f (by omega)
  omega

end TwinSuffix
end
end GSH.Mixed.Geom
