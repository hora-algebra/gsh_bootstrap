import GSH.Mixed.ChooseCheckpoint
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

namespace Dossier

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {explicit : Explicit p M V} {bank : Pay.Tape (Content p M V)}
    {hit : Int} {child : Pay.Owner (Content p M V)}


variable {i' j' : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d} {d₁ : Bid p M V}


variable {r₁ r₂ : Award}



open GSH.Control GSH.Opportunity

/-- Numerical bookkeeping. The K of this auxiliary selection index is
a small part of the physical reserve p.L.k. The latter need not coincide
with this K since the index only accounts for losses of availability. -/
theorem scales (p : Param) (K Θ η : Nat)
    (large : width K≤Θ) (lag : η≤Θ) (old : 1000000*(Θ+1)≤p.L.k)
    (reach : p.L.k≤(p.L.H+1)/2) :
    ∃ s₀ : Scales, Bounds p s₀ Θ η ∧ width K≤s₀.K ∧ 100*s₀.K≤10*p.L.H := by
  have ok : 10≤Θ := by
    have m := (margins K).2
    omega
  let s₀ : Scales :=
    ⟨100000*(Θ+1),2*Θ+421,2*Θ+401,1,by decide,by omega,by omega⟩
  exact ⟨s₀,⟨Nat.le_refl _,show 5*(100000*(Θ+1))+2*Θ+η+1<p.L.k by omega⟩,
    by dsimp only [s₀];omega,by dsimp only [s₀];omega⟩

end Dossier
end
end GSH.Mixed.Cold

