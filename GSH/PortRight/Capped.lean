module

public import GSH.PortRight.Shape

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


namespace Supply
variable (supply : Supply J E read l m)
    (ok : Segment L (u₀++t)) (trim : k≤3*g.d)
include supply ok trim

theorem capped (z₀ : V) (ch : Adjustment D M V)
    (full : F.stop (u₀++t)≤capAt F u₀ t k) :
    ∃ ω, Carries J E read l u₀ t k z₀ (ch.apply ω) := by
  let π : LowPlan p M V := ⟨none,vacant p,none⟩
  obtain ⟨ω,offer⟩ := issue supply.sizes ok.1 (headAt u₀) k π
    (read.pass T (read.C.act u₀,z₀) t).2 ch
  refine ⟨ω,?_⟩
  intro t' exposure _ _ _ _ kit _ _ _ _ _ _ _ _ _ wait
  rcases exposure with ⟨rfl,done⟩|later
  · exact wait.settleEnd kit offer rfl (done.resolve_right (Nat.not_lt_of_ge full))
      full supply.room
  exact False.elim (Nat.not_lt_of_ge full (coverCap trim ok.1 later
    (show 100*p.L.d+2+preserve E≤cost E l from Nat.le_add_right ..)).1)

theorem ordinary (z₀ : V) (cmd : Prepared E l (u₀++t) (headAt u₀) k ω π v₁)
    (service : VUniform J E read u₀ t k q m name π z₀ v₁)
    (range : VRange F u₀ t k q) (after : WellFormed L t) :
    Carries J E read l u₀ t k z₀ ω := by
  intro t' exposure valid _ _ _ kit _ _ _ _ _ _ _ _ _ wait
  rcases exposure with ⟨rfl,_⟩ | later
  · exact wait.settleOrd kit cmd (Same.self ..) service.announced range.live service.target
      supply.fresh supply.enough (service.correct valid (.inl rfl) rfl service.announced)
  have watch := (coverCap trim ok.1 later
    (show 100*p.L.d+2+preserve E≤cost E l from Nat.le_add_right ..)).2 q range.limited
  have fin := supply.sizes.fin
  have same := Same.window fin supply.later ok.1 valid.1 later
    (show scope (budget p l E.radius)+100≤cost E l from Nat.le_add_left ..)
  obtain ⟨p,address,live⟩ := extended service.announced after valid.1 ok.1 fin trim watch
    (by unfold preserve;omega)
  exact wait.settleOrd kit cmd same address live service.target supply.fresh supply.enough
    (service.correct valid (.inr watch) p address)

end Supply

end PortRight
end
end GSH.Mixed.Cold

