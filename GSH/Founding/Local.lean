module

public import GSH.Founding.Staged
public import GSH.Mixed.HHInput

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

/-- The local statement remaining at the splice of two high positions. -/
def RejoinLaw : Prop :=
  ∀ {α M V Aux : Type} {g : RawScale} {R : Raw α g}
    {s : GSH.Sites.Scale} {code : Code α M} {length b Θ n : Nat}
    {T : Action α M V} {p : Param} {U : Beacon.Tables p} {D : Beacon.Ports U n}
    {F : Almanac T R s code length (Record D M V b Aux)} {J : Dispatching F} {E₁ : Ledger F},
    Laws T → HHSetup J E₁ Θ → CanRejoin J E₁ Θ

end
end GSH.Founding
