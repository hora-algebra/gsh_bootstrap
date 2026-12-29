module

public import GSH.Founding.Station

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

theorem station (K : Service T p) (D : Beacon.Ports U n)
    (hv : Listed V) (μ : Fixture.Products M)
    (fresh : Coprime (2*K.τ) D.order) : Nonempty (StationData μ K D) := by
  obtain ⟨B,_⟩ := Inscription.ready K D hv (listed U ⟨_,K.mem⟩ hv) 0 0 0
  let w := Inscription.library B hv 1000
  let α := orders B.lamp μ
  let q := Inscription.guarded B w α
  obtain ⟨S,_,_,_,_,C,⟨labels⟩⟩ := Inscription.station B w α (initial T U)
  have pad : max (2*(μ.depth B.lamp:Int)*B.lamp.Q) (gauge μ B.lamp)≤q.config.pad := q.pad_le
  have fits := Int.le_trans (Int.le_max_right ..) pad
  refine ⟨_,q.config,S,B.lamp,C,B.factors,B.clock,labels,
    q.consistent,?_,q.early,stocked B w μ,Int.le_trans (Int.le_max_left ..) pad,
    fits,q.avoid,Int.le_trans fits (Int.le_of_lt (lower S)),lower S,B.separated fresh⟩
  have := B.gap.2
  have := B.positive
  change 10*B.stride<B.cutoff
  omega

end
end GSH.Founding
