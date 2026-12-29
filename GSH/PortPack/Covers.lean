module

public import GSH.PortPack.Readings

@[expose] public section

/-! The charged requests suffice for both ordinary and weak tests. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortPack

namespace West
variable (window : West A₀ E w h r a.output (budget p k l) δ)
include window

theorem pre : Earlier A₀ E w h r a.output δ where
  saved := window.kept
  rows z known _ lt age := by
    have := mono F w (Nat.le_of_lt lt)
    exact (window.low z known lt (low_cost window.ok known
      (by unfold neighbors budget;omega))).2
  visits j early p₀ far := window.settled j p₀.1 p₀.2.1
    (cost window.ok (before p₀ (by unfold budget;omega))) early far

theorem checks : A₀.Before F δ k l w a where
  covers z known lt age := by
    have := mono F w (Nat.le_of_lt lt)
    exact (window.low z known lt (low_cost window.ok known
      (by unfold neighbors budget;omega))).1
  visits j p₀ := window.live j p₀.1 p₀.2.1
    (cost window.ok (before p₀ (by unfold budget;omega)))

end West

namespace East
variable (window : East A₁ E w c.output (budget p k l) δ)
include window

theorem post (life : block (F.changed w) q≤block (F.changed w) c.output+capacity p)
    (m₀ : Mandate p M V) : Subsequent A₁ E w c.output q m₀ δ where
  columns z opened lt le := by
    have := mono F w (Nat.le_of_lt lt)
    have := mono F w le
    exact (window.low z opened.1 lt (low_cost window.ok opened.1
      (by unfold neighbors budget;omega))).2
  visits _ j attend lt early far _ := by
    have := mono F w (Nat.le_of_lt lt)
    have := mono F w (Nat.le_of_lt early)
    exact window.settled j lt attend (cost window.ok (by unfold neighbors budget;omega)) far

theorem checks : A₁.After F δ k l w c where
  covers z known lt age := by
    have := mono F w (Nat.le_of_lt lt)
    exact (window.low z known lt (low_cost window.ok known
      (by unfold neighbors budget;omega))).1
  anchors j e := by
    have g := ambient window.ok e (m:=budget p k l) (by unfold budget;omega)
    obtain ⟨i,⟨lt,_⟩,alive,large,_⟩ := e
    exact window.live j (by omega) alive g
end East

end PortPack

end
end GSH.Mixed.Cold

