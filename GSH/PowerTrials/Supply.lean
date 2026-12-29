module

public import GSH.PowerTrials.Extra

@[expose] public section

/-!
A geometric motion specifies the intended physical position of
each possible nominal trial and copy. The input does not refer
to trial rows, the certificate or any concrete coarse tag.
-/
set_option autoImplicit false
namespace GSH.PowerTrials
open Pinning Pulse Stages Physical High
open Pinning.Assembly
variable {A M V E C H : Type} {T : Avoider.Action A M V}
    {K : Kit T C} {P : Config E K.n K.τ}
    {j : P.J} {X : Input K P j} {B : Assembly P A K.k}
    {veto display : Int → Prop} {z : Int}
    {q : Family K.n} {c : Pulse.Offer C V} {f : Line A}
    {R : Rule C V H M K.n} {b : P.B} {u x y o : Int}
    {i : Fin P.copies} {t : B.F.Tag}

variable {r : Role K.n} {m α δ : Int} {U : Int → Int → Prop}
    {D : B.Draft z r j b u} {p : Point B z} {W : Protection B veto display}

open Mix.Period
variable {ℓ ρ h : Int} {v : Line A}

theorem guards (D : B.Draft z r j b u)
    (all : ∀ a d, U a d → D.Region α a)
    (pos : 0<h) (small : r=.inner → h≤P.Q₀) :
    (∃ x, ∀ a d, U a d → a%(B.F.lev K.n).L=x%(B.F.lev K.n).L) ∨
    (∃ c, ∀ a d, U a d → ∃ o, 0≤o ∧ o<B.F.a ∧ h∣o-c ∧ a%(B.F.lev K.n).L=o%(B.F.lev K.n).L) := by
  by_cases e : r=.inner
  · right
    refine ⟨α+P.D*u,?_⟩
    intro a d p
    have w := all _ _ p
    have hp : 0<(B.F.lev K.n).L := by
      obtain ⟨_,_,_,_⟩ := B.F.general (Nat.le_refl K.n)
      omega
    exact ⟨_,Int.emod_nonneg a (Int.ne_of_gt hp),w.low,w.guardPhase pos (small e),
      (Int.emod_emod ..).symm⟩
  · left
    refine ⟨α+P.D*D.value,?_⟩
    intro a d p
    have w := all _ _ p
    rw [←w.pin e,Int.emod_emod]

structure Domain (D : B.Draft z r j b u) (α : Int)
    (f v : Line A) (ℓ ρ h x : Int) (U : Int → Int → Prop) : Prop where
  pos : 0<h
  small : r=.inner → h≤P.Q₀
  per : Periodic h v
  word : Mix.Period.Same ℓ ρ f v
  start : (B.F.lev K.n).M+K.τ*h≤x
  warm : Warm h K.τ ℓ ρ x
  region : ∀ a d, U a d → D.Region α a
  whole : ∀ a d, U a d → (B.F.lev K.n).M+K.τ*h≤d ∧ Warm h K.τ ℓ ρ d ∧
    x%(h*K.τ)=d%(h*K.τ) ∧ d+30*B.F.N≤ρ

theorem Domain.sweep (d : Domain D α f v ℓ ρ h x U) (_w : Mode B r m) :
    Pulse.Sweep B.F.toFrame f v h ℓ ρ x U :=
  ⟨d.pos,d.per,d.word,d.start,d.warm,d.whole,guards D d.region d.pos d.small⟩

theorem Domain.supply (X : Input K P j)
    (d : Domain D α f v ℓ ρ h x U) (w : Mode B r m)
    (mode : ValidMode B.F.toFrame (track (core X B).Z f z) h ℓ ρ m) :
    Nonempty (Batch X B f z m U) :=
  K.choose_extra B.F X.get z (d.sweep w) mode

end GSH.PowerTrials

