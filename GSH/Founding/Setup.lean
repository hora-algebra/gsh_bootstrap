module

public import GSH.Calibration.Products
public import GSH.Inscription.Names
public import GSH.Mixed.Ink
public import GSH.Fixture.Inventory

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

abbrev Letters (U : Beacon.Tables p) (M V : Type) := Ink U M V × U.Point

def gauge (μ : Fixture.Products M) (L : Orbit.Lamp A) : Int :=
  ((μ.depth L+400)*L.Q.toNat : Nat)

structure Setup (μ : Fixture.Products M) (C : Equipment S D L.Q)
    (clock : Clock D a) : Prop where
  tune : Pilot.Tune G a
  gap : 10*G.D<L.Q
  pad : L.Q≤G.pad
  budget : Circuit.Budget G L n
  products : 2*(μ.depth L:Int)*L.Q≤G.pad
  cover : gauge μ L≤G.pad
  apart : 2*gauge μ L+9≤G.δ
  fits : gauge μ L≤S.F.N
  floor : G.pad<S.F.N
  separate : Coprime (2*K.τ) a.total

theorem lower (S : Station K G) : G.pad<S.F.N := by
  have : G.pad<S.F.a := S.B.lower_bound
  have a := S.width_bounds
  unfold Station.width at a
  omega

theorem listed (U : Beacon.Tables p) (hm : Listed M) (hv : Listed V) :
    Listed (Letters U M V) := (Ink.listed U hm hv).prod (Listed.fin _)

def initial (T : Action A M V) (U : Beacon.Tables p) : Letters U M V :=
  (⟨T.zero,fun _ _ => False,fun _ => none,fun _ _ => False,fun _ _ => False⟩,U.unit 0)

end
end GSH.Founding
