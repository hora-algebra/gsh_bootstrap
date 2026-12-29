module

public import GSH.PortRight.Ordinary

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


namespace Actual
variable (e : Actual J E W a c l u₀ u₁ rest k ω v₀ v₂ S x y i)
include e


theorem settleOrd (kit : Window J E W B Z l)
    (cmd : Prepared E l t (headAt u₀) k ω π v₁)
    (same : Same E t (u₀++rest) (headAt u₀) (budget p l E.radius))
    (address : VAddress F u₀ rest k q m name)
    (live : q<F.stop (u₀++rest))
    (target : π.target=some name)
    (fresh : J.minV≤m) (enough : E.times.near+E.times.delay≤m)
    (result : VOutcome J E read u₀ rest k q π z₀ v₁) :
    v₀=(read.pass T (read.C.act u₀,z₀) rest).2 := by
  obtain ⟨_,_,site,post⟩ := e.reached address live
  have next := e.move address live (by rw [e.loaded,cmd.plan,target]) fresh enough
  obtain ⟨j,paid⟩ := e.soft next kit.safe kit.wide (e.readied kit cmd same)
  unfold taskV at paid
  rw [e.loaded,cmd.plan,cmd.value] at paid
  rw [e.amount,result e.parallel site post e.split paid]

end Actual

end PortRight
end
end GSH.Mixed.Cold

