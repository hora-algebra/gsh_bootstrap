module

public import GSH.Mixed.Geom.Tiles
public import GSH.Mix.Causal
public import GSH.Fixture.Clock
public import GSH.Startup.Sweep

@[expose] public section

/-! A single early scale, independent of every late alphabet and
of the amount of room selected after the low clock. -/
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

namespace Line
variable (e : Line C a)

def scale : GSH.Sites.Scale where
  g := e.early.d.toNat+1
  R := 100*(e.early.d.toNat+1)
  δ := 100000000000*(e.early.d.toNat+1)
  gap := Nat.zero_lt_succ _
  large := by omega
  enough := by omega

theorem ratio : e.scale.δ=100000000000*e.scale.g := rfl

theorem wide (width : g.d=e.early.d.toNat) (bound : 1000*e.scale.δ≤L) :
    Wide e.scale g.d L := by
  exact ⟨by rw [width];rfl,Nat.le_refl _,by unfold scale;dsimp;omega,bound⟩

end Line

structure Extended (e : Line C a) : Prop where
  roof : 10^8*((10000*S.F.N+1)^3)≤e.early.d
  high : 100000*S.F.N≤e.early.d
  angle : e.early.reach=10000*S.F.N
  band : e.early.Ys=100*(e.scale.R:Int)
  width : 100000000≤e.h

end
end GSH.Fixture

