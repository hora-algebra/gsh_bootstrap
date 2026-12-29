module

public import GSH.Founding.Local
public import GSH.PortWorld.Complete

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

open Geom GSH.Fixture Incidence Hot
variable {e : Fixture.Line C a} {k : Fixture.First e} {P : Area k} {length h : Nat}
    {Z : Type} {b c reserve : Nat} {k₁ : Fixture.First e} {r₁ : Fixture.Level k₁}
    {N : r₁.System Z c} {P₁ : Area k₁}
open Dossier
variable {Θ η : Nat} {schedule : GSH.Control.Scales}

set_option maxHeartbeats 3000000 in
theorem Place.evaluate (join : RejoinLaw)
    (box : Place μ clock P length) (labels : Inscription.Labels C (Founding.Letters U M V))
    (num : LedgerBounds p h Θ) (tune : Dossier.Bounds p schedule Θ η)
    (spare : Beacon.Ports.required p ≤ n) : Whole.Rooted T := by
  obtain ⟨r,valid,φ,N,reserve,special,floor,w⟩ :=
    box.compiled h (Fixture.charges p h h (Fixture.cost p h) 0)
  exact Calibration.Phase.complete
    (ρ₀:=r) (G₀:=box.agenda h r) (φ:=φ) (N':=N)
    (F₀:=box.actual φ.area N reserve)
    (e₀:=box.sizes.extended) (ready:=e.west box.long) (laws:=box.laws)
    special num tune spare w box.setup box.sizes rfl
    (fun _ => rfl) (fun _ => rfl) (by decide) floor
    (box.compatible h r φ.area N reserve valid)
    (box.same h r φ.area N reserve) box.hv (defaultRecord T D) labels
    (join box.laws)

end
end GSH.Founding
