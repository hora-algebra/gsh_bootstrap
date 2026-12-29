module

public import GSH.Founding.Marks

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}

open Geom GSH.Recall GSH.Incidence Hot Bulletin
variable {Aux : Type} {g : RawScale} {R : Raw A g}
    {s : GSH.Sites.Scale} {code : Code A M} {length b l d : Nat}
    {F : Almanac T R s code length (Record D M V b Aux)}
    {J : Dispatching F} {E₁ : Ledger F}

variable (J : Dispatching F) (ready : (reset F).Prompt J.S J.B)
    (L : Orbit.Lamp A) (Z : D.E.Coarse L.k) (near : Nat)

theorem cloned_snapshot :
    Snapshot (clone J ready) ((clone J ready).ledgerAt L Z near) =
    Snapshot J (J.ledgerAt L Z near) := by
  funext w v
  unfold Snapshot
  rw [cloned_obstruction,cloned_announce,cloned_close,cloned_fallback,cloned_all]
  rfl

theorem cloned_valid {r : Roll D A M V Aux b g.d}
    (h : Roll.Valid (F:=reset F) r (clone J ready) ((clone J ready).ledgerAt L Z near) l) :
    r.Valid J (J.ledgerAt L Z near) l := by
  have permit := h.permit
  have signal := h.signal
  rw [cloned_permit] at permit
  rw [cloned_signal] at signal
  refine ⟨⟨?_,h.cover.view⟩,h.certified,permit,signal⟩
  intro w v k
  rw [←cloned_snapshot J ready L Z near]
  exact h.cover.all k

end
end GSH.Founding
