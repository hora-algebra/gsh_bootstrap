module

public import GSH.Founding.Setup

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

structure StationData (μ : Fixture.Products M) (K : Service T p) (D : Beacon.Ports U n) where
  E : Type
  G : Pinning.Config E K.n K.τ
  S : Station K G
  lamp : Orbit.Lamp A
  ports : Equipment S D lamp.Q
  factors : Orbit.Factors lamp
  clock : Clock D factors
  labels : Inscription.Labels ports (Letters U M V)
  ok : Setup μ ports clock

def orders (L : Orbit.Lamp A) (μ : Fixture.Products M) : Necklaces.Budget where
  pad := max (2*(μ.depth L:Int)*L.Q) (gauge μ L)
  tolerance := 2*gauge μ L+9
  table := bound L
  losses := 0

theorem stocked (B : Inscription.Ready K D X) (w : Inscription.Data B) (μ : Fixture.Products M) :
    let a := orders B.lamp μ
    Circuit.Budget (Inscription.guarded B w a).config B.lamp n := by
  intro α
  let q := Inscription.guarded B w α
  exact ⟨Fixture.count D.order.toNat,q.display,q.room.2,(Inscription.copies B w α).1⟩

end
end GSH.Founding
