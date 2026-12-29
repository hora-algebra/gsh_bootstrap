module

public import GSH.Founding.CloneBase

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

theorem cloned_announce :
    ((clone J ready).ledgerAt L Z near).announce = (J.ledgerAt L Z near).announce := by
  funext w i
  unfold Ledger.announce
  cases h : PortRef.folded length (Journal.erase w) i with
  | none => erw [h] <;> rfl
  | some x => erw [h] <;> cases x <;> rfl

theorem cloned_close :
    ((clone J ready).ledgerAt L Z near).closeAt = (J.ledgerAt L Z near).closeAt := by rfl

theorem cloned_obstruction :
    ((clone J ready).ledgerAt L Z near).obstruction = (J.ledgerAt L Z near).obstruction := by
  funext w i j
  unfold Ledger.obstruction
  rw [cloned_announce]
  rfl

theorem cloned_all :
    (clone J ready).all = J.all := by rfl

theorem cloned_newer :
    (reset F).newer = F.newer := by rfl

theorem cloned_fallback :
    (clone J ready).fallback = J.fallback := by
  funext t j
  unfold Dispatching.fallback
  rw [cloned_adjustment,cloned_closing]
  rfl

theorem cloned_reissue :
    Reissue (reset F) = Reissue F := by rfl

theorem cloned_balance :
    (clone J ready).balance = J.balance := by
  funext w t
  unfold Dispatching.balance
  rw [cloned_fallback]
  rfl

end
end GSH.Founding
