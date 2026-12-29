module

public import GSH.Mixed.Geom.SmoothPayment

@[expose] public section

/-! Synchronizing the entire state after a common nonterminal
award. Its initial cache and position are the only earlier
components required here. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}


open Dossier
variable {i₁ : Nat}

namespace SmoothSite
variable (h : SmoothSite F S.first (S.script t) (S₁.script t') q)
include h

theorem advance (base : S.first=S₁.first) (cache : S.cache=S₁.cache)
    (m : FirstGap t i) (m' : FirstGap t' i₁)
    (eq : S.position t i=S₁.position t' i₁) (le : S.position t i≤q)
    (z : Mandate p M V) :
    let S₂ := S.advance F t i z
    let S₃ := S₁.advance F t' i₁ z
    S₂.first=S₃.first ∧ S₂.start=S₃.start ∧ S₂.cache=S₃.cache ∧
      SmoothSite F S₂.first (S₂.script (t.drop i)) (S₃.script (t'.drop i₁)) q := by
  have same : S.place t i=S₁.place t' i₁ := by rw [place,place,eq]
  have fund : S.aperture F t i z=S₁.aperture F t' i₁ z := by
    rw [aperture,aperture,h.uncut base cache eq le]
  have step : S.install F t i z=S₁.install F t' i₁ z := by rw [Dossier.install,Dossier.install,same,fund]
  have ids : (S.advance F t i z).first=(S₁.advance F t' i₁ z).first := by
    rw [advance_first,advance_first,eq]
  refine ⟨ids,?_,?_,?_⟩
  · simp only [Dossier.advance,same,step]
  · simp only [Dossier.advance,same,step,fund]
  refine ⟨?_,?_,?_,h.stamped base m m' eq le z,?_,?_,
    Pending.clear _ _,by rw [ids];exact Pending.clear _ _⟩
  · unfold Almanac.permitted
    rw [advance_full];exact h.first
  · unfold Almanac.permitted
    rw [advance_full];exact h.second
  · rw [advance_full,advance_full];exact h.same
  · change Alive (F.line (erase ((S.advance F t i z).script (t.drop i)))) q
    rw [advance_full];exact h.here
  change q<(F.line (erase ((S₁.advance F t' i₁ z).script (t'.drop i₁)))).bound
  rw [advance_full];exact h.later

end SmoothSite
end
end GSH.Mixed.Cold

