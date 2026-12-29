module

public import GSH.Mixed.Geom.LaterSites
public import GSH.Mixed.Geom.SignedPorts
public import GSH.Mixed.CountU

@[expose] public section

/-! Alignment of complete, active port records in different
letter coordinates. The input and output offsets need not be
zero. All nominal shifts preserve the exact counters. -/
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


namespace PortRef

structure Shift (a a' : PortRef α M V D b Aux d) (x y : Nat) : Prop where
  data : a.data=a'.data
  input : a.input+y=a'.input+x
  output : a.output+y=a'.output+x

namespace Shift
variable (e : a.Shift a' x y) (f : c.Shift c' x y)
include e

theorem symm : a'.Shift a y x := ⟨e.data.symm,e.input.symm,e.output.symm⟩
theorem kind : a.kind=a'.kind := congrArg (fun d => d.val.kind) e.data
theorem saved : a.saved=a'.saved := congrArg (fun d => d.val.payload) e.data

theorem halt (size : Wide s g.d L) : a.haltAt s+y=a'.haltAt s+x := by
  have := size.facts
  have := size.large
  have := e.input
  unfold haltAt
  rw [e.data]
  omega

theorem moved : Bidding.Moved ((y:Int)-x) a a' := by
  have := e.output
  have := e.input
  refine ⟨e.kind.symm,e.saved.symm,by omega,?_,?_⟩
  · unfold left;rw [e.data];omega
  unfold right;rw [e.data];omega

theorem left : a'.left=a.left+((y:Int)-x) := e.moved.left
theorem right : a'.right=a.right+((y:Int)-x) := e.moved.right

include f

theorem join (early : a.output≤c.input) : a.Join c ↔ a'.Join c' := by
  have := e.output
  have := f.input
  unfold Join
  rw [←Incidence.mate.iff early,←Incidence.mate.iff (by omega),e.kind,e.saved,f.kind,f.saved,
    e.data,f.data,show c.input-a.output=c'.input-a'.output by omega]

theorem mate (one : a.Mate c L t) (old : a'.Known L u) (last : c'.Known L u) :
    a'.Mate c' L u :=
  ⟨old,last,by have := e.output;have := f.input;have := one.positions;omega,
    (e.join f one.2.2.1).mp one.2.2.2⟩

theorem item : a'.item c'=(a.item c).shift ((y:Int)-x) := e.moved.item f.moved

end Shift
end PortRef

end
end GSH.Mixed.Cold
