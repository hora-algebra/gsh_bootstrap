module

public import GSH.Mixed.Geom.RoleOutput

@[expose] public section

/-! The exact part of a matched packet needed by each signed
and ordinary comparison. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}


open GSH.Bidding


namespace MiddleShift
variable (h : MiddleShift a a' x y)
include h

theorem right_eq : EqAt U ((y:Int)-x) a.right a'.right := by
  rw [h.right];exact EqAt.move ..

theorem back : WAt U ((y:Int)-x) a.back a'.back := by
  rw [PortRef.back,PortRef.back,←h.kind,
    ←show {a.saved with extra:=a'.saved.extra}=a'.saved from h.data]
  exact h.right_eq.past a.saved _

theorem ahead : EAt U ((y:Int)-x) a.ahead a'.ahead := by
  rw [PortRef.ahead,PortRef.ahead,←h.kind,
    ←show {a.saved with extra:=a'.saved.extra}=a'.saved from h.data]
  exact h.left.ahead a.saved _

theorem row : RowsAt U ((y:Int)-x) a.row a'.row := by
  rw [PortRef.row,PortRef.row,←h.kind,
    ←show {a.saved with extra:=a'.saved.extra}=a'.saved from h.data]
  exact h.right_eq.finish a.saved _

theorem column : ColumnsAt U ((y:Int)-x) a.column a'.column := by
  rw [PortRef.column,PortRef.column,←h.kind,
    ←show {a.saved with extra:=a'.saved.extra}=a'.saved from h.data]
  exact h.left.start a.saved _

theorem writes : a.Writes ↔ a'.Writes := by rw [PortRef.Writes,PortRef.Writes,h.kind]

theorem signs (k : MiddleShift c c' x y) :
    GSH.Beacon.Signed U a.row c.column ↔ GSH.Beacon.Signed U a'.row c'.column :=
  same_signed h.row k.column

theorem recipe (k : MiddleShift c c' x y) :
    ItemAt U ((y:Int)-x) (a.blend c).goal (a'.blend c').goal ∧
    (a.blend c).onLeft=(a'.blend c').onLeft ∧
    (a.blend c).onRight=(a'.blend c').onRight := by
  rw [PortRef.blend,PortRef.blend,←h.kind,←k.kind,
    ←show {a.saved with extra:=a'.saved.extra}=a'.saved from h.data,
    ←show {c.saved with extra:=c'.saved.extra}=c'.saved from k.data]
  split
  · split
    · exact ⟨h.left.pair k.right_eq a.saved c.saved,rfl,rfl⟩
    exact ⟨.first h.left (k.right_eq.sub (span a.saved.y)) _,rfl,rfl⟩
  exact ⟨.last k.right_eq (h.left.add (span c.saved.x)) _ _,rfl,rfl⟩

end MiddleShift

theorem RoleSeam.strict (h : RoleSeam L t u x y i j)
    (old : c.Known L t) (after : i≤c.output) (wf : WellFormed L u)
    (active : (F.line u).site j) :
    ∃ c', c'.Known L u ∧ MiddleShift c c' x y ∧ j<c'.output := by
  obtain ⟨c',yes,move,le⟩ := h.known old after
  obtain ⟨_,_,_,inst,_,id,_⟩ := Spot.installed (A:=F.actual _ wf) yes
  have := inst.geometry
  have := F.space.facts
  exact ⟨c',yes,move,Nat.lt_of_not_ge fun ge => inst.void (by omega) (by omega) active⟩

end
end GSH.Mixed.Cold

