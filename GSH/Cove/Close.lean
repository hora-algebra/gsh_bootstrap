module

public import GSH.Cinder.Start
public import GSH.Mixed.Debit

@[expose] public section

/-!
Only the end of the left frame and the beginning of the
right frame enter the pairing test. Absolute coordinates,
the high policy and all numerical claims are immaterial.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
variable {a a' c c' z z' : PortRef A M V D b Aux d}
    {u v w x t y r t' : Program A M V D b Aux d}
    {f g : Frame A M (Record D M V b Aux) d}

def name (u : Program A M V D b Aux d)
    (f : Frame A M (Record D M V b Aux) d) : PortRef A M V D b Aux d :=
  ⟨Basis.erase f,headAt u,endAt u f⟩

theorem known (live : f.kind≠.passive) (valid : f.Admissible L)
    (eq : t=u++f.emit++v) : (name u f).Known L t :=
  Spot.here (u:=u) (f:=f) (v:=v) ⟨eq,live,valid⟩

theorem width_advance (u : Program A M V D b Aux d)
    (f : Frame A M (Record D M V b Aux) d) :
    headAt (u++f.emit)=(name u f).output := by
  rw [head_advance]
  change _=headAt u+f.writing.length
  simp [headAt]

structure West (a z : PortRef A M V D b Aux d) : Prop where
  left : a.kind.left=z.kind.left
  right : a.kind.right=z.kind.right
  trim : a.data.val.endTrim=z.data.val.endTrim
  y : a.saved.y=z.saved.y

structure East (a z : PortRef A M V D b Aux d) : Prop where
  kind : a.kind=z.kind
  trim : a.data.val.startTrim=z.data.val.startTrim
  x : a.saved.x=z.saved.x

theorem West.symm (p : West a z) : West z a :=
  ⟨p.left.symm,p.right.symm,p.trim.symm,p.y.symm⟩

theorem East.symm (p : East a z) : East z a :=
  ⟨p.kind.symm,p.trim.symm,p.x.symm⟩

theorem mate_move (p : West a a') (q : East c c')
    (left : a'.Known L t') (right : c'.Known L t')
    (moved : a.output+c'.input=a'.output+c.input) (linked : a.Mate c L t) :
    a'.Mate c' L t' := by
  have l := linked.2.2.1
  refine ⟨left,right,by omega,?_⟩
  have k := (mate.iff l).mpr linked.2.2.2
  apply (mate.iff (show a'.output≤c'.input by omega)).mp
  rw [show c'.input-a'.output=c.input-a.output by omega]
  unfold mate at *
  rw [←p.left,←p.right,←q.kind,←p.y,←q.x,←q.trim,←p.trim]
  exact k

end Cove
end
end GSH.Fixture

