module

public import GSH.PortRight.Capped

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortRight
open PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {u₀ u₁ rest : Incidence.Program A M V D b Aux g.d}
    {k₀ k₁ : Nat} {ω : Incidence.Closing D M V} {π : LowPlan p M V}
    {name : VName p}

variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {z₀ : V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {read : ((J.press E cap phi).agenda.queries L).Reader}


theorem Supply.offer (supply : Supply J E read l m)
    (past : History L u₀) (tail : Segment L t)
    (trim : k≤3*g.d) (cap : Tape.pending u₀≤k) (z₀ : V) (ch : Adjustment D M V) :
    ∃ ω, Carries J E read l u₀ t k z₀ (ch.apply ω) := by
  have ok := past.extend tail
  by_cases live : capAt F u₀ t k < F.stop (u₀++t)
  · obtain ⟨v,e,text⟩ := Entire.exists J E ok
    obtain ⟨_,_,_,_,slot,range⟩ := e.smallV supply.active supply.sizes.fin supply.hv
      supply.rates supply.buffer text live
    obtain ⟨π,name,z,service⟩ := supply.rules text past cap live slot z₀
    obtain ⟨ω,cmd⟩ := issue supply.sizes ok.1 (headAt u₀) k π z ch
    exact ⟨ω,supply.ordinary ok trim z₀ cmd service range tail.1⟩
  exact supply.capped ok trim z₀ ch (Nat.le_of_not_gt live)


end PortRight
end
end GSH.Mixed.Cold

