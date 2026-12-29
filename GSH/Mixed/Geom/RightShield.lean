module

public import GSH.Mixed.Geom.MicroView

@[expose] public section

/-! A common protected right hypothesis for the high-high
and single-U contacts.  The last possible marker query lies
inside the protected literal strip. -/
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

open GSH.Mix.Microscopic GSH.Mix.Runs
variable {d h k : Nat} {B₀ : GSH.Orbit.Lamp α} {τ : Int}

structure RightShield (R : Raw α g) (w : Word α) (b n₂ : Nat) : Prop where
  guard : CoverRight R w b n₂
  wide : ∃ k, Bare R w b n₂ k ∧ b+k*g.d+20*g.d≤n₂

theorem RightShield.of_bare (bare : Bare R w b d k)
    (within : n₂≤w.length) (short : k+2*g.d≤g.period)
    (front : b+k*g.d+20*g.d≤n₂) (back : n₂+g.d+k*g.d≤d) :
    RightShield R w b n₂ :=
  ⟨⟨by omega,within,d,k,bare,short,back⟩,k,bare.inside (Nat.le_refl _) (by omega),front⟩

def Sunlit (T : Action α M V) (K : Control R) (w : Word α) (t : Tape α M D g.d)
    (b n₂ : Nat) : Prop :=
  Straight K w b n₂ ∧ ∀ i, K.coord w b<i → i+4*g.d≤K.coord w n₂ →
    (observed T R t i).2=none

theorem Group.Sender.sunlit (send : Sender K w B) (test : RightTest P w b)
    (link : ToHigh K w B b) (guard : CoverRight R w b n₂) (text : t=K.project w T y) :
    Sunlit T K w t b n₂ := by
  obtain ⟨_,_,_,_,_,_,_,fixed,read⟩ := send.present test link guard text
  exact ⟨fixed,fun i past endAt => by rw [read i past endAt]⟩

theorem HighMeeting.sunlit (high : HighMeeting K w n a b n₂)
    (prior : PriorShape P w a) (test : RightTest P w b) (text : t=K.project w T y) :
    Sunlit T K w t b n₂ := by
  have := high.placed
  exact ⟨high.straight,fun i past endAt => by
    rw [high.unchanged prior test text (by omega) endAt (Or.inr past)]⟩

namespace Sunlit
variable (shines : Sunlit T K w t b n₂)
    (guard : RightShield R w b n₂) (text : t=K.project w T y)
    (small : B₀.Q≤(g.d:Int))
include shines

theorem unmarked (past : K.coord w b<h) (within : d+4*g.d≤K.coord w n₂) :
    Unmarked (observed T R t) h d :=
  fun i lo hi => shines.2 i (by omega) (by omega)

include guard text small

theorem marker :
    ∃ τ, Next (B₀.right (line R.letter (letters t))) (K.coord w b) τ ∧
      τ+B₀.k+4*(g.d:Int)≤K.coord w n₂ := by
  obtain ⟨_,bare,room⟩ := guard.wide
  exact shines.1.marker text bare room small

theorem clear (past : K.coord w b<h)
    (next : Next (B₀.right (line R.letter (letters t))) (K.coord w b) τ) :
    Unmarked (observed T R t) h (τ+B₀.k).toNat := by
  obtain ⟨_,bare,room⟩ := guard.wide
  have := shines.1.by_marker text bare room small next
  have := next.2.1
  have := B₀.kp
  exact shines.unmarked past (by omega)

end Sunlit
end
end GSH.Mixed.Geom
