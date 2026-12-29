module

public import GSH.Mixed.Geom.EarlyCosts

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
open GSH.Mixed GSH.Mixed.PacketSpec GSH.Mixed.Geom GSH.Mixed.Cold
open GSH.Avoider GSH.Mix.Tiles GSH.Terminal GSH.Necklaces GSH.Dispatch
open scoped Classical
noncomputable section

variable {A M V E J H Y Z : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {lamp : Orbit.Lamp A} {a : Orbit.Factors lamp}
    {C : Equipment S D lamp.Q}
    {e : Line C a} {k : First e}
    {L : Nat} {g : RawScale} {s : GSH.Sites.Scale}
    {R : Raw A g} {code : Code A M}
    {F : Almanac T R s code L Y}

variable {r : Level k} {N : r.System Z c} {area : Area k}
    {reserve : Nat} {letter : A} {clock : Dispatch.Clock D a}
    {b h : Nat} {Aux : Type}


open Bridging Relocation Dossier

theorem clockPace (h : Nat) : 4*(h+23)≤Bidding.horizon h := by
  unfold Bidding.horizon Opportunity.m0
  have k := Nat.mul_le_mul_left (h+10) (show 1≤h+10 by omega)
  rw [Nat.mul_one] at k
  omega

theorem Windows.high {l budget extra Θ η : Nat} {s₀ : GSH.Control.Scales}
    (w : Windows N code reserve (charges p h l budget extra))
    (area : Area k) {F : Almanac T (area.chart N reserve letter) e.scale code L
      (Incidence.Record D M V b Aux)}
    (J : Dispatching F) (clock : Dispatch.Clock D a)
    (bounds : Bounds p s₀ Θ η) (timing : Opportunity.width h≤s₀.K)
    (long : 100*s₀.K≤10*p.L.H) (size : L≤80*(ground N reserve).base)
    (tiny : (((area.τ+400)*lamp.Q.toNat:Nat):Int)≤S.F.N) (pre : area.pre=e.scale.δ) :
    HighRange (J.ledgerAt lamp clock.coarse h) (area.control N reserve letter)
      s₀ Θ η budget extra :=
  ⟨bounds,clockPace h,timing,long,size,area.small_margin N tiny,
    Nat.le_of_eq pre.symm,w.full,w.scan⟩

end
end GSH.Fixture
