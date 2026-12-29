module

public import GSH.Incidence.Weak

@[expose] public section

/-! Formulas at completed ports. -/
set_option autoImplicit false
namespace GSH.Incidence
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {A M V Aux : Type} {T : Avoider.Action A M V}
    {p : Param} {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {b : Nat}
open Geom Beacon
variable {d : Nat} {k j : Kind}
    {r t : Record D M V b Aux} {l z l' z' x y : Int}
open Mix.Residues
variable {δ : Int}

namespace EqAt

theorem past (a : EqAt U δ z z') (r : Record D M V b Aux) (k : Kind) :
    WAt U δ (r.back k z) (r.back k z') := by
  unfold Record.back
  split
  · exact .right a _ _
  exact .single (a.sub _)

theorem ahead (a : EqAt U δ l l') (r : Record D M V b Aux) (k : Kind) :
    EAt U δ (r.ahead k l) (r.ahead k l') := by
  unfold Record.ahead
  split
  · exact .left a _
  exact .single (a.add _)

theorem item (a : EqAt U δ l l') (c : EqAt U δ z z') (r : Record D M V b Aux) (k : Kind) :
    ItemAt U δ (r.localItem k l z).goal (r.localItem k l' z').goal := by
  unfold Record.localItem
  split
  · split
    · exact .pair a c _ _ _
    exact .first a (c.sub _) _
  exact .last c (a.add _) _ _

theorem pair (a : EqAt U δ l l') (c : EqAt U δ z z') (r t : Record D M V b Aux) :
    ItemAt U δ (r.pair t l z).goal (r.pair t l' z').goal :=
  .pair a c _ _ _

end EqAt

theorem raw_past (a : EqAt U δ l l') (c : EqAt U δ z z') (w : EqAt U δ x y)
    (r t : Record D M V b Aux) (k j : Kind) :
    U.past (r.localItem k l z).goal (t.back j x) ↔
    U.past (r.localItem k l' z').goal (t.back j y) :=
  (a.item c r k).past (w.past t j)

theorem raw_ahead (a : EqAt U δ l l') (c : EqAt U δ z z') (w : EqAt U δ x y)
    (r t : Record D M V b Aux) (k j : Kind) :
    U.tests (r.localItem k l z).goal (t.ahead j x) ↔
    U.tests (r.localItem k l' z').goal (t.ahead j y) :=
  (a.item c r k).tests (w.ahead t j)

end
end GSH.Incidence
