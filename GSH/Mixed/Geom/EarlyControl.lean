module

public import GSH.Mixed.Geom.EarlyStage
public import GSH.Mixed.Geom.Seated
public import GSH.Return.Cross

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


def Line.slack (e : Line C a) : Nat := (S.F.N+e.early.reach).toNat

theorem Line.room (e : Line C a) : S.F.N+e.early.reach≤(e.slack:Int) := by
  unfold slack
  omega


namespace Extended
variable (e₀ : Extended e)


theorem scheme (area : Area k) (N : r.System Z c)
    {F : Almanac T (area.chart N reserve letter) e.scale code L Y}
    (layout : F.P=e₀.grid) (many : 9<c)
    (laws : Laws T) (last : Boundary.AtLast F) (fin : F.Final) :
    Return.Scheme F (r.circuit N) (area.control N reserve letter) e.slack := by
  refine ⟨laws,last,fin,e₀.stage area N layout many,?_,ground_fits N reserve,e.room,?_,?_⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rw [layout,e₀.step]
    exact Int.dvd_refl _
  · change lamp.Q≤(lamp.Q.toNat:Int)
    omega

def seated (area : Area k) (N : r.System Z c)
    {F : Almanac T (area.chart N reserve letter) e.scale code L Y}
    (layout : F.P=e₀.grid) :
    Startup.Seated (area.control N reserve letter) F (r.circuit N) := by
  refine Startup.Seated.actual (area.basis N reserve) letter
    (Int.toNat_of_nonneg (Int.le_of_lt lamp.qp)) (e₀.fits N rfl layout) ?_ ?_
  · change e.early.Ys≤N.s.C
    have := e.broad;have := e.positive;have := k.reserve
    have z : k.Z≤N.s.C := N.nearC
    omega
  · change 2*(area.pre:Int)≤k.Z
    have := area.bounded;have := e.positive;omega

end Extended
end
end GSH.Fixture
