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

theorem cloned_starts :
    ((clone J ready).ledgerAt L Z near).permittedStart =
    (J.ledgerAt L Z near).permittedStart := by
  funext supply origin w i j
  unfold Ledger.permittedStart Ledger.archive
  rw [cloned_announce,cloned_obstruction]
  rfl

theorem cloned_notice :
    ((clone J ready).ledgerAt L Z near).notice =
    (J.ledgerAt L Z near).notice := by
  funext w t old i
  cases i with
  | zero => rfl
  | succ i =>
    unfold Ledger.notice Ledger.signal
    rw [cloned_announce]; rfl

theorem same_shots {W : Type} {a b : Shots W p M V} (h : a.draw=b.draw) : a=b := by
  cases a
  cases b
  cases h
  rfl

theorem cloned_pages :
    (clone J ready).pages ((clone J ready).ledgerAt L Z near) =
    J.pages (J.ledgerAt L Z near) := by
  funext w v
  apply same_shots
  funext t i j
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Dispatching.pages,Screening.filter,Screening.test,Screening.passAt,
      Ledger.gate,cloned_starts,Source.shots,Source.draw,Dispatching.source,cloned_all]
    rfl

end
end GSH.Founding
