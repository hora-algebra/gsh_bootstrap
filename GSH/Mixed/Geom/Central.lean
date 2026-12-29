module

public import GSH.Mixed.Geom.SignedQuiet

@[expose] public section

/-! A nonempty exposed support is the true common phased
word. The low agreement type on it is checked in the separate
count service. No choice of a projected opposite age is used. -/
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

structure Central (P : Pins K) (w : Word α) (F : Run α) (a b : Nat) : Prop where
  exposed : Exposed K w F a b
  active : K.kind (F.count R)≠.passive
  shifted : Shifted P w a F
  legal : P.Legal F b
  xlow : 2*(K.pre:Int)<F.leftAge R a
  xhigh : F.leftAge R a<2*(g.base:Int)
  ylow : 88*(g.base:Int)<F.rightAge R b
  far : b+40*K.C*F.q<F.hi
  edge : F.hi<b+1502*g.base*F.q

theorem Exposed.central (seam : Exposed K w F a b) (active : K.kind (F.count R)≠.passive)
    (west : PriorShape P w a) (east : RightTest P w b) (safe : SignedRight K w b) :
    Central P w F a b := by
  have := seam.order
  have := seam.before
  have := seam.after
  have := K.margins
  have := K.wide
  have := g.positive
  have high := west.incoming.limit seam.trueRun (by omega)
  have low := seam.armed active safe
  obtain ⟨big,full⟩ := seam.long active high
  rcases west.measure seam.trueRun (by omega) with none|motion
  · omega
  rcases east.shape.measure seam.trueRun (by omega) with none|⟨_,edge,legal⟩
  · omega
  exact ⟨seam,active,motion,legal,low,high,big,full,edge⟩

namespace Central
variable {G : Run α} (h : Central P w F a b)
include h

theorem reach : F.start R+2*K.pre*F.q≤a ∧ b+88*g.base*F.q≤F.stop R := by
  have left := h.exposed.trueRun.west_lt (a:=a) (2*K.pre)
  have right := h.exposed.trueRun.east_le (b:=b) (88*g.base)
  have := h.xlow
  have := h.ylow
  unfold Run.pos at left
  omega

theorem unique (other : Central P w G a b) : F=G := by
  have := h.shifted.past
  have := h.shifted.support.offset
  have := h.shifted.live
  have := other.shifted.past
  have := other.shifted.support.offset
  have := other.shifted.live
  exact h.shifted.support.unique other.shifted.support (by omega)

theorem on_left (motion : Shifted P w a G) : F=G := by
  have := h.shifted.past
  have := h.shifted.support.offset
  have := h.shifted.live
  have := motion.past
  have := motion.support.offset
  have := motion.live
  exact h.shifted.support.unique motion.support (by omega)

theorem on_right (ok : G.Yes R w 0) (lo : G.lo≤b) (hi : b+2*g.d≤G.hi) : F=G := by
  have := h.exposed.before
  have := h.exposed.order
  have := h.far
  have := K.margins
  have := Nat.le_mul_of_pos_right (40*K.C) h.exposed.trueRun.positive
  exact h.exposed.trueRun.unique ok (by omega)

theorem not_large (aligned : F.Aligned R b) (east : RightTest P w b) : F.q≤K.Q₀ := by
  apply Nat.le_of_not_gt
  intro large
  have := h.exposed.trueRun.small
  have := h.exposed.before
  have := h.exposed.order
  have := h.far
  have := K.margins
  have := K.wide
  have := g.positive
  have := Nat.le_mul_of_pos_right (40*K.C) h.exposed.trueRun.positive
  exact P.lamp.noEast (by rw [←P.period];exact Int.ofNat_lt.mpr large)
    h.exposed.trueRun.support.primitive (P.aligned h.exposed.trueRun aligned)
    (fun i lo hi => h.exposed.trueRun.support.letters _ (by omega) (by omega))
    (Int.ofNat_le.mpr h.exposed.trueRun.small) east.reject

end Central
end
end GSH.Mixed.Geom
