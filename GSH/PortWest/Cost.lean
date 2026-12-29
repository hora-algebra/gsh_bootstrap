module

public import GSH.PortPack.Supply
public import GSH.Mixed.Geom.SmoothLive
public import GSH.Mixed.Geom.SmoothSpot
public import GSH.Mixed.Geom.SmoothVoices

@[expose] public section

/-! Truncating a raw spelling through a non-site can change the
earlier cost by at most the look-ahead of a single tick. -/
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

open GSH.Beacon
variable {w' : Journal A M (Record D M V b Aux) g.d}

namespace Fiber

theorem one (P Q : GSH.Recall.Line) (d : Nat) (same : ∀ j, j≤k → Alive P j → Alive Q j)
    (le : i+40*d≤k) : P.clock d i≤Q.clock d i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ih := ih (by omega)
    rw [GSH.Recall.Line.clock_succ,GSH.Recall.Line.clock_succ]
    by_cases paid : P.pick i<P.bound ∧ P.pick i≤i+40*d
    · have site : P.site (P.pick i) := (search _ _ _).yes paid.1
      have min : min i P.bound≤P.pick i := (search _ _ _).lower
      obtain ⟨live,yes⟩ := same _ (Nat.le_trans paid.2 (by omega)) ⟨paid.1,site⟩
      have e := Q.tick_one d (i:=i) (by omega) live yes paid.2
      have := P.unit d i
      omega
    have e : P.tick d i=0 := ite_eq_right paid
    omega

theorem approximate (P Q : GSH.Recall.Line) (d : Nat)
    (same : ∀ j, j≤k → Alive P j → Alive Q j)
    (le : i≤k) : P.clock d i≤Q.clock d i+40*d := by
  by_cases short : i≤40*d
  · have h := P.at_most d (Nat.zero_le i)
    rw [GSH.Recall.Line.clock_zero] at h
    omega
  have x := P.at_most d (Nat.sub_le i (40*d))
  have y := Q.ordered d (Nat.sub_le i (40*d))
  have z := one P Q d same (i:=i-40*d) (by omega)
  omega

end Fiber

end PortPack

end
end GSH.Mixed.Cold

