module

public import GSH.Mixed.Geom.EarlyGrid
public import GSH.Realm.Chart
public import GSH.Rejoin.Later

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



namespace Extended
variable (e₀ : Extended e)


theorem fits (N : r.System Z c)
    {F : Almanac T R e.scale code L Y} (physical : g.d=e.early.d.toNat)
    (layout : F.P=e₀.grid) : Startup.Fits F (r.circuit N) := by
  have np := S.F.toFrame.positive
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [layout]
    exact product S
  · rw [layout]
    rfl
  · change e.early.d=(g.d:Int)
    rw [physical,Int.toNat_of_nonneg (Int.le_of_lt e.positive)]
  · change 0≤e.early.reach
    rw [e₀.angle];omega
  · change e.early.reach≤(g.d:Int)
    rw [physical]
    have := e.spine;omega
  · change 300*e.early.Ys≤((50000000*e.scale.R:Nat):Int)
    rw [e₀.band];omega

theorem range (N : r.System Z c)
    {F : Almanac T R e.scale code L Y} (physical : g.d=e.early.d.toNat)
    (layout : F.P=e₀.grid) (many : 9<c) : Startup.Range F (r.circuit N) := by
  refine ⟨e₀.fits N physical layout,?_,e.tower,e.spine.2,r.localClock N many⟩
  change 4*S.F.N+e.early.reach≤F.P.B
  rw [layout,e₀.depth,e₀.angle]
  have := S.F.toFrame.positive;omega

theorem stage (area : Area k) (N : r.System Z c)
    {F : Almanac T (area.chart N reserve letter) e.scale code L Y}
    (layout : F.P=e₀.grid) (many : 9<c) :
    Rejoin.Stage F (r.circuit N) (area.control N reserve letter) := by
  refine ⟨e₀.range N rfl layout many,Int.le_of_eq e₀.band.symm,area.enough,e.spine.1,?_⟩
  rw [layout,e₀.delay]
  have := S.F.toFrame.positive;omega

end Extended
end
end GSH.Fixture
