module

public import GSH.Mixed.Geom.EarlyControl
public import GSH.Activity.Illumination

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


namespace First
variable (k : First e)

theorem absolute : a.total∣k.lens.T := by
  apply Int.dvd_trans _ k.bottom.div
  apply Int.dvd_trans _ e.period.factor
  exact Int.dvd_trans e.number.small (Int.dvd_mul_left ..)

theorem exact_order (clock : Dispatch.Clock D a) : D.order∣k.lens.T := by
  apply Int.dvd_trans _ k.absolute
  apply Int.dvd_trans _ a.fine
  rw [a.product,clock.absolute,clock.forward,←Int.mul_assoc]
  exact Int.dvd_mul_right ..

theorem rough_order (clock : Dispatch.Clock D a) : clock.coarse.order∣k.lens.T := by
  rw [←clock.rough]
  exact Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_trans a.weight
    (Int.dvd_trans a.base k.absolute))

theorem stride : e.early.step∣k.lens.T :=
  Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_trans e.stage k.bottom.div)

end First


namespace Extended
variable (e₀ : Extended e)


theorem sufficient (k : First e) (clock : Dispatch.Clock D a)
    {F : Almanac T R e.scale code L (Incidence.Record D M V b Aux)}
    (physical : g.d=e.early.d.toNat) (layout : F.P=e₀.grid)
    (wide : k.cap≤b) (large : 500*(e.scale.R:Int)+3*e.early.d≤k.Y) :
    Almanac.Sufficient k.lens F := by
  refine ⟨?_,?_,?_,k.total clock⟩
  · rw [physical];exact wide
  · rw [physical,Int.toNat_of_nonneg (Int.le_of_lt e.positive)]
    exact large
  · rw [layout,e₀.step]
    exact k.stride

theorem lit (k : First e) (clock : Dispatch.Clock D a)
    {F : Almanac T R e.scale code L (Incidence.Record D M V b Aux)}
    (physical : g.d=e.early.d.toNat) (layout : F.P=e₀.grid)
    (wide : k.cap≤b) (large : 500*(e.scale.R:Int)+3*e.early.d≤k.Y) :
    Almanac.Lit k.lens F lamp clock.coarse := by
  refine ⟨e₀.sufficient k clock physical layout wide large,?_,
    k.exact_order clock,k.rough_order clock⟩
  rw [physical]
  have := e.before;have := lamp.look;have := lamp.bp
  change lamp.k+e.early.d.toNat≤500*((100*(e.early.d.toNat+1):Nat):Int)
  omega

end Extended
end
end GSH.Fixture
