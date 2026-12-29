module

public import GSH.Pilot.Distant

@[expose] public section

/-!
A family of identical queries and rows works for all the
copies. Additional legal physical lifts can be determined
after a concrete nominal tag and arm are known.
-/
set_option autoImplicit false
namespace GSH.Pilot
open Orbit Pinning Pinning.Assembly Physical Stages High PowerTrials
open Mix.Residues
variable {A E M V C H : Type} {T : Avoider.Action A M V}
    {K : Pulse.Kit T C} {P : Config E K.n K.τ}
    {B : Assembly P A K.k} {L : Lamp A} {a : Factors L}
    {u : Orbit.Demand a} {f g : Line A}
    {z x y d q p t₀ m v ℓ ρ η α κ : Int} {j : P.J} {b : P.B}
    {r : Role K.n} {D : B.Draft z r j b η}

variable {X : Input K P j} {veto display : Int → Prop}
    {W : Protection B veto display} {E₀ : Point B z}
    {mode : Mode B r m} {i : Fin P.copies} {t : B.F.Tag}

noncomputable abbrev Launch (X : Input K P j) (D : B.Draft z r j b η)
    (a : Factors L) (f : Line A) (m q d p ℓ ρ v α : Int) :=
  Batch X B (shift f p) z m (motion D a q d p ℓ ρ v α)

theorem supply (X : Input K P j) (S : Stretch L f g q d ℓ ρ)
    (D : B.Draft z r j b η) (a : Factors L)
    (small : r=.inner → q≤P.Q₀)
    (rep : (p+x)%(q*K.τ)=v%(q*K.τ))
    (large : (B.F.lev K.n).M+K.τ*q≤x) (warm : Pulse.Warm q K.τ (ℓ-p) (ρ-p) x)
    (mode : Mode B r m)
    (valid : Pulse.ValidMode B.F.toFrame (track (PowerTrials.core X B).Z (shift f p) z)
      q (ℓ-p) (ρ-p) m)
    (α : Int) :
    Nonempty (Launch X D a f m q d p ℓ ρ v α) :=
  (motion_domain S D a small rep large warm α).supply X mode valid

namespace Launch
variable {J : Launch X D a f m q d p ℓ ρ v α}
    {w : Int}

theorem all (J : Launch X D a f m q d p ℓ ρ v α) (mode : Mode B r m)
    (E₀ : Point B z) (W : Protection B veto display)
    (fine : Digit P.D α) (i : Fin P.copies) :
    ∃ t x y, (Batch.order J D mode E₀ W).Issued i t x y ∧
      (∀ w, veto w → ¬B.marked w t.1) ∧ B.Aphase t.1=α ∧ D.Region α x :=
  Batch.passive _ _ _ _ _ fine i

theorem accept (sel : Slot u f g q d ℓ ρ K.τ v κ)
    (req : (Batch.order J D mode E₀ W).Issued i t x y)
    (phase : B.Aphase t.1=α)
    (legal : Class B a q p v w) (safe : Margins B L q d p ℓ ρ w) :
    (u.Passes d 0 f (p+w) ∧ (L.Q<q → L.allowed q g (p+w) κ)) ∧
    West X B t x w m (cut (shift f p) 0 w) ∧
    ∀ h, Mix.Period.Same 0 (30*B.F.N) (shift (shift f p) w) h → East X B t y m h := by
  have inside : motion D a q d p ℓ ρ v α x w :=
    ⟨req.region mode.ext phase,legal,safe⟩
  exact ⟨passes sel inside,Batch.selected req inside⟩

end Launch
end GSH.Pilot
