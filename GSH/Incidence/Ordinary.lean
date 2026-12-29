module

public import GSH.Incidence.Residue

@[expose] public section

/-! Ordinary signs under simultaneous change of origin. -/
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

def RowsAt (U : Tables p) (δ : Int) (r s : Past p) :=
  U.channel.table.store 0 r.row=U.channel.table.store δ s.row

def ColumnsAt (U : Tables p) (δ : Int) (a b : Future p) :=
  U.channel.table.offer 0 a=U.channel.table.offer δ b

theorem same_signed {r s : Past p} {a b : Future p}
    (i : RowsAt U δ r s) (j : ColumnsAt U δ a b) : Beacon.Signed U r a ↔ Beacon.Signed U s b :=
  U.channel.table.agree i j

namespace EqAt

theorem row (a : EqAt U δ x y) (t : Finish p) :
    RowsAt U δ (Past.atEnd t x) (Past.atEnd t y) := by
  unfold RowsAt
  simp only [Forecast.Table.store,Past.row,Past.atEnd,a.place]

theorem column (a : EqAt U δ x y) (t : Forecast.Start (Color p)) :
    ColumnsAt U δ (Future.place t x) (Future.place t y) := by
  unfold ColumnsAt
  simp only [Forecast.Table.offer,Future.place,a.place]

theorem start (a : EqAt U δ x y) (r : Record D M V b Aux) (k : Kind) :
    ColumnsAt U δ (r.column k x) (r.column k y) := by
  unfold Record.column
  split
  · exact a.column _
  exact (a.add (span r.x)).column _

theorem finish (a : EqAt U δ x y) (r : Record D M V b Aux) (k : Kind) :
    RowsAt U δ (r.row k x) (r.row k y) := by
  simp only [Record.row]
  split
  · exact a.row _
  exact (a.sub (span r.y)).row _

end EqAt

theorem same_low (a : EqAt U δ z z') (c : EqAt U δ l l')
    (r t : Record D M V b Aux) (k j : Kind) :
    Beacon.Signed U (r.row k z) (t.column j l) ↔ Beacon.Signed U (r.row k z') (t.column j l') :=
  same_signed (a.finish r k) (c.start t j)
end
end GSH.Incidence
