module

public import GSH.Founding.Neutral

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

def clone (J : Dispatching F) (ready : (reset F).Prompt J.S J.B) : Dispatching (reset F) where
  E := J.E
  I := J.I
  H := J.H
  K := J.K
  P := J.P
  S := J.S
  B := J.B
  num := J.num
  reg := J.reg
  step := J.step
  ready := J.ready
  prompt := ready
  minV := J.minV

variable (J : Dispatching F) (ready : (reset F).Prompt J.S J.B)
    (L : Orbit.Lamp A) (Z : D.E.Coarse L.k) (near : Nat)

theorem cloned_permit (l : Nat) :
    PortProbe.Permit ((clone J ready).ledgerAt L Z near) l =
    PortProbe.Permit (J.ledgerAt L Z near) l := by
  funext w i j x y
  exact propext ⟨fun h => ⟨h.ok,h.kept,h.low,h.live,h.settled⟩,
    fun h => ⟨h.ok,h.kept,h.low,h.live,h.settled⟩⟩

theorem cloned_signal (l : Nat) :
    PortSignal.signal ((clone J ready).ledgerAt L Z near) l =
    PortSignal.signal (J.ledgerAt L Z near) l := by
  funext w i j x y z
  exact propext ⟨fun h => ⟨h.ok,h.regular,h.kept,h.low,h.here,h.live,h.settled⟩,
    fun h => ⟨h.ok,h.regular,h.kept,h.low,h.here,h.live,h.settled⟩⟩

end
end GSH.Founding
