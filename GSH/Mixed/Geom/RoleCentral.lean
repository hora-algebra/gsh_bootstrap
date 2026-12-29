module

public import GSH.Mixed.Geom.RoleTail
public import GSH.Mixed.PartedPost

@[expose] public section

/-! Data of the central active port of an aligned high flight.
The auxiliary table of unrelated J calls is deliberately
excluded. Comparisons use the exact port fields and the
nominal start residue. -/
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


def PortRef.CoreEq (a a' : PortRef α M V D b Aux d) :=
  {a.saved with extra:=a'.saved.extra}=a'.saved

structure MiddleShift (a a' : PortRef α M V D b Aux d) (x y : Nat) : Prop where
  kind : a.kind=a'.kind
  data : a.CoreEq a'
  left : EqAt U ((y:Int)-x) a.left a'.left
  output : a.output+y=a'.output+x
  trim : a.data.val.endTrim=a'.data.val.endTrim

namespace MiddleShift
variable (e : MiddleShift a a' x y)
include e

theorem right : a'.right=a.right+((y:Int)-x) := by
  have := e.output
  unfold PortRef.right
  rw [e.trim]
  omega

theorem opening : a.saved.left=a'.saved.left := by
  have eq := congrArg Record.left e.data;exact eq
theorem closing : a.saved.right=a'.saved.right := by
  have eq := congrArg Record.right e.data;exact eq
theorem spanX : a.saved.x=a'.saved.x := by
  have eq := congrArg Record.x e.data;exact eq
theorem spanY : a.saved.y=a'.saved.y := by
  have eq := congrArg Record.y e.data;exact eq
theorem source : a.saved.source=a'.saved.source := by
  have eq := congrArg Record.source e.data;exact eq

theorem symm : MiddleShift a' a y x := by
  refine ⟨e.kind.symm,?_,?_,e.output.symm,e.trim.symm⟩
  · unfold PortRef.CoreEq
    rw [←show {a.saved with extra:=a'.saved.extra}=a'.saved from e.data]
  have f := e.left.add ((y:Int)-x)
  unfold EqAt at *
  rwa [Int.add_sub_cancel,show a.left+((y:Int)-x)=a.left-((x:Int)-y) by omega,
    eq_comm] at f

open Hot

theorem cache : Transport.post ((y:Int)-x) a.cache=a'.cache := by
  have t : EqAt U ((y:Int)-x) a.right a'.right := by
    rw [e.right];exact EqAt.move ..
  refine Prod.ext (Transport.shift_pos t) ?_
  change a.saved.right.packet=_
  rw [e.closing]
  rfl

theorem mate (other : c.Shift c' x y) (pair : a.Mate c L t)
    (old : a'.Known L u) (new : c'.Known L u) :
    a'.Mate c' L u := by
  have start := pair.positions
  have := e.output
  have := other.input
  refine ⟨old,new,by omega,?_⟩
  apply (mate.iff (by omega)).mp
  have prev := (mate.iff pair.2.2.1).mpr pair.2.2.2
  rw [←e.kind,←e.trim,←other.kind,←other.saved,←other.data,
    show c'.input-a'.output=c.input-a.output by omega]
  rw [←show {a.saved with extra:=a'.saved.extra}=a'.saved from e.data]
  exact prev

end MiddleShift
end
end GSH.Mixed.Cold

