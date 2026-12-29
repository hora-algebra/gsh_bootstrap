module

public import GSH.Founding.Clone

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

theorem cloned_adjustment :
    (clone J ready).adjustment = J.adjustment := by
  funext x u
  cases x <;> cases u <;> rfl

theorem cloned_closing :
    (clone J ready).closing = J.closing := by rfl

theorem cloned_debit :
    (reset F).debit J.S J.reg J.step = F.debit J.S J.reg J.step := by rfl

theorem cloned_openOK :
    (reset F).OpenOK near = F.OpenOK near := by rfl

theorem cloned_endOK :
    (reset F).EndOK (B:=L) Z near = F.EndOK (B:=L) Z near := by rfl

theorem cloned_future :
    (reset F).FutureReady = F.FutureReady := by rfl

theorem cloned_past :
    (reset F).PastReady = F.PastReady := by rfl

theorem cloned_voice :
    ((clone J ready).ledgerAt L Z near).voice.row = (J.ledgerAt L Z near).voice.row := by rfl

theorem cloned_voiceCol :
    ((clone J ready).ledgerAt L Z near).voice.column = (J.ledgerAt L Z near).voice.column := by rfl

theorem cloned_writer :
    (reset F).writer = F.writer := by rfl

theorem cloned_request {Keys Origins : Type} :
    Shots.request (p:=p) (K:=Keys) (Y:=Origins) (reset F) =
    Shots.request (p:=p) (K:=Keys) (Y:=Origins) F := by rfl

theorem cloned_qualified :
    ((clone J ready).ledgerAt L Z near).pilot.Qualified =
    (J.ledgerAt L Z near).pilot.Qualified := by rfl

end
end GSH.Founding
