module

public import GSH.Service.Offset

@[expose] public section

/-!
Left-only exposures. The closing gap is the key, regardless
of the order of the representative position and this key.
This lookup does not consult the subsequent pairing test.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}

namespace PortData
variable {d : Nat}
    (x : PortData A M V D b Aux d)

def allowed := x.val.kind.left ∧ x.val.kind.right=false ∧ x.val.payload.y≠none

def displacement := (x.val.endTrim.val:Int)-span x.val.payload.y

theorem range : -(b:Int)≤displacement x ∧ displacement x≤3*(d:Int) := by
  have := span.bounded x.val.payload.y
  unfold displacement
  omega

end PortData

namespace PortRef
variable {d : Nat} (m : PortRef A M V D b Aux d)

theorem representative :
    m.saved.atU m.right=(m.output:Int)+PortData.displacement m.data := by
  unfold Record.atU right PortData.displacement saved
  omega

end PortRef

namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    {t t' : Incidence.Program A M V D b Aux g.d} {i j a : Nat}
    {m : PortRef A M V D b Aux g.d}

def closedAt (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :=
  (PortRef.lookup L t i).map PortRef.data

include F in
theorem length_pos : 0<L := by have := F.space.facts;omega

include F in
theorem closed_marked : Marked (closedAt (A:=A) (M:=M) (V:=V) (D:=D)
    (b:=b) (Aux:=Aux) (g:=g) (L:=L)) :=
  PortRef.read_data F.ha F.hm F.hd F.length_pos

def uDisplacement (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :=
  ((closedAt (L:=L) t i).map PortData.displacement).getD 0

def uTest (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :=
  ∃ x, closedAt (L:=L) t i=some x ∧ PortData.allowed x

def uData (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :=
  if uTest (L:=L) t i then
    (Marked.relative F.seam (uDisplacement (L:=L) t i) t i).bind (East.read S)
  else none

end Almanac
end
end GSH.Mixed.Cold
