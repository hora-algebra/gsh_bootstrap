module

public import GSH.PortPair.Short
public import GSH.PortFront.Receive

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Fixture GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

namespace PortRight
variable {A M V Aux : Type} {d L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {t u v w x y : Incidence.Program A M V D b Aux d}
    {f f' : Geom.Frame A M (Record D M V b Aux) d}
open GSH.Fixture.Cove

def Relay (f : Geom.Frame A M (Record D M V b Aux) d)
    (x : Incidence.Program A M V D b Aux d)
    (f' : Geom.Frame A M (Record D M V b Aux) d) :=
  mate d f.kind f.payload f.endTrim f'.kind f'.payload f'.startTrim (headAt x)

namespace Relay
variable (h : Relay f x f')
include h

theorem own (a : f.Admissible L) (c : f'.Admissible L)
    (u v : Incidence.Program A M V D b Aux d) :
    (name u f).Own (name (u++f.emit++x) f') L (u++f.emit++x++f'.emit++v) := by
  have active : f.kind≠.passive := by
    intro no;have z := h.1;rw [no] at z;contradiction
  have live : f'.kind≠.passive := by
    intro no;have z := h.2.2.2.1;rw [no] at z;contradiction
  have start : (name u f).output+headAt x=(name (u++f.emit++x) f').input := by
    change _=headAt (u++f.emit++x)
    rw [head_advance,width_advance]
  have le : (name u f).output≤(name (u++f.emit++x) f').input := by omega
  refine .inr ⟨known active a (v:=x++f'.emit++v) (by simp [List.append_assoc]),
    known live c rfl,le,(mate.iff le).mp (mate.cap.mpr ?_)⟩
  rw [←start,Nat.add_sub_cancel_left]
  exact h

theorem fresh (T : Action A M V) (L : Nat) : Relay (Cove.renew T L f) x f' := by
  exact ⟨rfl,rfl,h.2.2⟩

theorem history (large : 3*d<L) (c : f'.Admissible L) (ok : WellFormed L (x++f'.emit++v)) :
    History L x := by
  have live : f'.kind≠.passive := by
    intro no;have z := h.2.2.2.1;rw [no] at z;contradiction
  have w := before_active live c ok (by omega)
  exact ⟨w,brief w (Nat.lt_of_le_of_lt (mate.short h) large)⟩

end Relay

end PortRight
end
end GSH.Mixed.Cold

