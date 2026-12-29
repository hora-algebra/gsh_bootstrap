module

public import GSH.Mixed.Geom.Nominal

@[expose] public section

/-! A high contact with the origin of the physical sender
identified on the structural line. All lengths are in letters.
No motion, award, or schedule inferred from the physical tag
is assumed to have been selected on that line. -/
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

structure HighOrigin (P : Pins K) (w : Word α) (y : Run α → Prior → D)
    (A : Timeline T R s C L D) (n a b n₂ j : Nat) : Prop where
  high : HighMeeting K w n a b n₂
  before : PriorShape P w a
  after : RightTest P w b
  quiet : SignedRight K w b
  room : n+5*g.d≤a
  small : seamMargin K≤s.R
  fit : L≤80*g.base
  text : A.text=K.project w T y
  site : A.line.site j
  live : j<A.stop
  start : n+K.coord w b≤j+a
  endAt : j≤K.coord w b
  motion : K.coord w b≤j+100*s.R ∨
    ∃ F, Shifted P w a F ∧ F.lo+K.coord w b≤j+a+100*s.R

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ j)
include h

theorem classify (act : U₀.Actual y) (active : U₀.frame.kind≠.passive) :
    U₀.run.hi<a ∨ b<U₀.run.lo ∨ Crossing P U₀ a b :=
  h.high.classify h.before h.after h.quiet h.room act active

theorem length : K.coord w b+1502*g.base*g.d≤K.coord w n₂ := by
  have := h.high.long
  have := h.high.straight.fix n₂ (by omega) (Nat.le_refl _)
  omega

theorem readable (motion : Shifted P w a F)
    (start : n+K.coord w b<i+a) (onset : F.lo+K.coord w b≤i+a) :
    CleanRun T R A.text i (K.coord w b-seamMargin K) F.q (atGap F a (K.coord w b)) := by
  have raw := h.high.view h.text
  have := h.length
  have := Nat.le_mul_of_pos_right (1502*g.base) g.positive
  have := K.scales
  have := motion.live
  refine ⟨shifted_least motion.support.support.primitive _,motion.support.small,?_⟩
  intro k low high
  rw [h.high.unchanged h.before h.after h.text (by omega) (by omega) (Or.inl (by omega))]
  let x := k+a-K.coord w b
  have range : n≤x ∧ x<a ∧ k+a=K.coord w b+x ∧ F.lo≤x := by unfold x;omega
  rw [raw x k range.1 range.2.1 range.2.2.1,motion.support.support.letters _
    (by omega) (by omega)]
  unfold atGap shift
  congr 2
  omega

theorem approach : Approach A j (K.coord w b) := by
  have := h.start
  have := A.space.facts
  rcases h.motion with close|⟨F,motion,onset⟩
  · exact Or.inl (by omega)
  exact Approach.pure _ h.small (Nat.le_refl _)
    ((h.readable (i:=j+200*s.R) motion (by omega) (by omega)).low A.space.align)

end HighOrigin
end
end GSH.Mixed.Geom
