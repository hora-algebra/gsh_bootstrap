module

public import GSH.Mixed.Geom.EarlyArea
public import GSH.Rightward.Window

@[expose] public section

/-! A final choice of the raw window half-width. The footprint
does not depend on that width, so one upper bound serves every
inward transfer, in addition to the high seam and right window. -/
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


open Rightward

structure Windows (N : r.System Z c) (code : Code A M) (reserve cap : Nat) : Prop where
  seam : seamSpace e.scale (ground N reserve) code
  viewed : viewedSpace e.scale (ground N reserve) code (extent (ground N reserve) (r.circuit N))
  inward : ∀ {cost : Nat}, cost≤cap → inwardSpace e.scale (ground N reserve) code cost

def radiusNeeded (N : r.System Z c) (code : Code A M) (cap : Nat) : Nat :=
  let g := ground N 0
  let s := e.scale
  let span := stripWidth s g code (4000*g.base)
  let look := extent g (r.circuit N)+s.δ+500*s.R+span+20*g.d
  2*(look+seamCost s g code+stripLength s g code (4000*g.base) cap+span)

theorem windows (N : r.System Z c) (code : Code A M) {cap : Nat}
    (large : radiusNeeded N code cap≤reserve) : Windows N code reserve cap := by
  let g := ground N reserve
  let s := e.scale
  let span := stripWidth s g code (4000*g.base)
  let look := extent g (r.circuit N)+s.δ+500*s.R+span+20*g.d
  have all : look+seamCost s g code+stripLength s g code (4000*g.base) cap+span≤Trial.reach g := by
    have start : reserve≤g.G := Nat.le_add_left .. 
    change 2*(look+seamCost s g code+stripLength s g code (4000*g.base) cap+span)≤reserve at large
    unfold Trial.reach
    omega
  refine ⟨?_,?_,?_⟩
  · change seamCost s g code+span≤Trial.reach g;omega
  · change look≤Trial.reach g;omega
  · intro cost ok
    have le : stripLength s g code (4000*g.base) cost≤stripLength s g code (4000*g.base) cap :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right
        (Nat.div_le_div_right (Nat.mul_le_mul_right s.δ ok)) _)
    change stripLength s g code (4000*g.base) cost+span≤Trial.reach g
    omega

end
end GSH.Fixture
