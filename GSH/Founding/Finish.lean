module

public import GSH.Founding.Evaluate
public import GSH.Mixed.Geom.LedgerBasis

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

theorem RejoinLaw.universal (join : RejoinLaw) : Whole.Universal := by
  intro A M V nonempty ha hm hv T laws
  obtain ⟨letter⟩ := nonempty
  obtain ⟨j,h,Θ,s₀,η,u,bd⟩ := Fixture.ledger_basis ha hm hv T laws
  obtain ⟨μ,E,G,S,L,a,C,clock,e,k,P,length,⟨box⟩,⟨labels⟩⟩ :=
    prepare j.K j.separate ha hm hv letter laws
  exact Place.evaluate join box labels u bd (Nat.le_refl _)

theorem conditional (join : RejoinLaw) (ha : Listed A) (L : Lang A) (regular : Regular L) :
    AtMost 1 L :=
  Whole.Universal.bound (RejoinLaw.universal join) ha L regular

end
end GSH.Founding
