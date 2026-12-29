module

public import GSH.Mixed.Geom.EpochGuard
public import GSH.Mixed.Wire

@[expose] public section

/-! Compatibility of bare protected tapes with cutting the external
wire and then loading one common history. -/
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

open GSH.Mix.Runs GSH.Recall GSH.Mixed.Cold
variable {u v u' v' : Tape α M D g.d} {cost center source : Nat}
  {W : Almanac T R s C L D}


namespace Protected

variable {X₀ : Type} {f f' : Wire α M D X₀ g.d}

theorem wired (h : Protected R (Wire.bare f) (Wire.bare f') a (Trial.reach g))
    (hard : W.Final) (room : inwardSpace s g C cost) (empty : seals v=0)
    (wf : WellFormed L (v++Wire.bare (cutSeal f).1))
    (wf' : WellFormed L (v++Wire.bare (cutSeal f').1))
    (before : source≤headAt v+a) :
    (v++Wire.bare (cutSeal f).1=v++Wire.bare (cutSeal f').1 ∧
      Through (v++Wire.bare (cutSeal f).1)) ∨
    Inward W (v++Wire.bare (cutSeal f).1) (v++Wire.bare (cutSeal f').1) source cost := by
  have old : WellFormed L (v++(cutSeal (Wire.bare f)).1) := by rwa [Wire.cut]
  have new : WellFormed L (v++(cutSeal (Wire.bare f')).1) := by rwa [Wire.cut]
  simpa only [Wire.cut] using h.renew hard room empty old new before

theorem wired_first (h : Protected R (Wire.bare f) (Wire.bare f') 0 (Trial.reach g))
    (hard : W.Final) (room : inwardSpace s g C cost) (empty : seals v=0)
    (wf : WellFormed L (v++Wire.bare (cutSeal f).1))
    (wf' : WellFormed L (v++Wire.bare (cutSeal f').1)) :
    (v++Wire.bare (cutSeal f).1=v++Wire.bare (cutSeal f').1 ∧
      Through (v++Wire.bare (cutSeal f).1)) ∨
    Inward W (v++Wire.bare (cutSeal f).1) (v++Wire.bare (cutSeal f').1) (headAt v) cost :=
  h.wired hard room empty wf wf' (Nat.le_refl _)

end Protected
end
end GSH.Mixed.Geom
