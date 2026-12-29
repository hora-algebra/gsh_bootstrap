module

public import GSH.Mixed.Geom.SmoothTrials

@[expose] public section

/-! All records required by a left reading depend only on the
smooth prefix and the visits already paid there. -/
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


namespace SmoothSite
variable (h : SmoothSite F r w v q)
include h

theorem records (law : Laws T) (prompt : F.SmoothPrompt J.S J.B)
    (voice : E.voice=F.voices U J.prompt) (tuned : Tuned E)
    (large : 10^6≤E.times.near) (site : Attend (F.changed w) q) (start : r≤q)
    (u : Start p M V) :
    EchoTable.before F w q=EchoTable.before F v q ∧
    Archive.projection E w u.past r q=Archive.projection E v u.past r q ∧
    Queue.table J E w r q u=Queue.table J E v r q u := by
  refine ⟨h.old_table,h.projected prompt voice site start _,?_⟩
  funext σ e
  have other := (h.same_visit (Nat.le_refl _)).mp site
  exact propext ⟨h.trial_one law prompt voice tuned large site start,
    h.symm.trial_one law prompt voice tuned large other start⟩

end SmoothSite
end
end GSH.Mixed.Cold

