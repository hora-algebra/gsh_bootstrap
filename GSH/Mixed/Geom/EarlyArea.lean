module

public import GSH.Mixed.Geom.EarlyAllowance

@[expose] public section

/-! The leading piece of a count run reserves δ letters for
site clearance. This is decided before the low machine. -/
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


def First.activeArea (k : First e) (τ : Nat)
    (early : 2*lamp.Q.toNat+2≤τ) (small : (τ:Int)≤e.early.d)
    (high : 20*(e.scale.δ:Int)≤k.Z) : Area k where
  pre := e.scale.δ
  τ := τ
  ample := by change 100*e.early.d.toNat≤100000000000*(e.early.d.toNat+1);omega
  bounded := by
    have : e.early.d≤(e.scale.δ:Int) := by
      change e.early.d≤((100000000000*(e.early.d.toNat+1):Nat):Int)
      omega
    omega
  early := early
  small := small

namespace Line
variable (e : Line C a)

theorem width (bound : 1000*e.scale.δ≤L) : Wide e.scale e.early.d.toNat L := by
  exact ⟨rfl,Nat.le_refl _,by unfold scale;dsimp;omega,bound⟩

theorem west (long : 5*(e.scale.δ:Int)≤e.early.step) :
    Geom.West.Ready S e.scale e.early.step := by
  refine ⟨?_,long⟩
  change S.F.N≤1000*((e.early.d.toNat+1:Nat):Int)
  have := e.large;omega

theorem wide_angle : 10*lamp.k<(e.scale.δ:Int) := by
  change 10*lamp.k<((100000000000*(e.early.d.toNat+1):Nat):Int)
  have := e.before;have := lamp.look;have := lamp.bp;omega

end Line

theorem Area.small_margin (area : Area k) (N : r.System Z c)
    (tiny : (((area.τ+400)*lamp.Q.toNat:Nat):Int)≤S.F.N) :
    seamMargin (area.control N reserve letter)≤e.scale.R := by
  change (area.τ+400)*lamp.Q.toNat≤100*(e.early.d.toNat+1)
  have := e.large;omega

end
end GSH.Fixture
