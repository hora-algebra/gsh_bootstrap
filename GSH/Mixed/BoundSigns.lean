module

public import GSH.Mixed.EqualBook
public import GSH.Mixed.CurrentCache

@[expose] public section

/-!
Simultaneously translating the two positions in a signed pilot,
also when the older record is a pure replacement field.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Mixed.PacketSpec GSH.Incidence
open scoped Classical
noncomputable section
variable {M V : Type} {p : Param} {U : Beacon.Tables p}
    {δ x y : Int} {i j k : Nat} {u : Start p M V} {a b : Message p}

structure DisclosureAt (U : Beacon.Tables p) (δ : Int) (a b : Message p) : Prop where
  present : a.present ↔ b.present
  slot : a.isSlot ↔ b.isSlot
  life : a.life=b.life
  weak : a.weak ↔ b.weak
  row : a.present → RowsAt U δ a.row b.row

structure SignalAt (U : Beacon.Tables p) (δ : Int) (a b : Message p) : Prop
    extends DisclosureAt U δ a b where
  column : a.present → ColumnsAt U δ a.column b.column

theorem SignalAt.silent (U : Beacon.Tables p) (δ : Int) :
    SignalAt U δ (.absent p) (.absent p) :=
  ⟨⟨Iff.rfl,Iff.rfl,rfl,Iff.rfl,False.elim⟩,False.elim⟩

theorem DisclosureAt.initial (U : Beacon.Tables p) (u : Start p M V) (x y : Int) :
    DisclosureAt U (y-x) (.old (u.held x)) (.old (u.held y)) := by
  unfold Start.held
  cases u.owner with
  | none => exact (SignalAt.silent ..).toDisclosureAt
  | some z =>
    cases d : designated u.past with
    | none => exact (SignalAt.silent ..).toDisclosureAt
    | some t =>
      refine ⟨Iff.rfl,Iff.rfl,rfl,Iff.rfl,fun _ => ?_⟩
      change U.channel.table.store 0 (t.1.shift (-x)).reveal =
        U.channel.table.store (y-x) (t.1.shift (-y)).reveal
      rw [Row.shifted U.channel,Row.shifted U.channel,
        U.channel.table.store_twice,U.channel.table.store_twice]
      congr 1
      omega
end
end GSH.Mixed.Cold

