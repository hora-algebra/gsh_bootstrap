module

public import GSH.PortPair.Cross

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Fixture GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

namespace PortRight
variable {A M V Aux P : Type} {d L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {t : Incidence.Program A M V D b Aux d}
    {u u' v v' w x : Wire A M (Record D M V b Aux) P d}
    {f f' : Geom.Frame A M (Record D M V b Aux × P) d}
open GSH.Fixture.Cove

def Connects (f : Geom.Frame A M (Record D M V b Aux × P) d)
    (v : Wire A M (Record D M V b Aux) P d)
    (f' : Geom.Frame A M (Record D M V b Aux × P) d)
    (v' : Wire A M (Record D M V b Aux) P d) :=
  (f=f' ∧ v=v') ∨ ∃ x : Wire A M (Record D M V b Aux) P d,
    v=x++f'.emit++v' ∧ Relay (f.mapPayload Prod.fst) x.bare (f'.mapPayload Prod.fst)

theorem through (left : ActiveFrame L w u f v)
    (right : ActiveFrame L w u' f' v')
    (met : (Cove.name u.bare (f.mapPayload Prod.fst)).Mate
      (Cove.name u'.bare (f'.mapPayload Prod.fst)) L t)
    (pos : 0<L) : Connects f v f' v' := by
  have active : headAt u+L≤headAt u' := Nat.le_trans left.length (by
    change endAt u f≤headAt u'
    have e : endAt u.bare (f.mapPayload Prod.fst)≤headAt u'.bare := met.2.2.1
    change headAt u.bare+f.writing.length≤headAt u'.bare at e
    simpa only [headAt,endAt,Wire.bare_letters] using e)
  have early : u.length<u'.length := by
    rcases Nat.lt_trichotomy u.length u'.length with before|eq|after
    · exact before
    · have e := (left.same right eq).1
      rw [e] at active
      omega
    have := right.before left after
    have := right.length
    omega
  obtain ⟨z,pre,post⟩ := left.later right early
  refine .inr ⟨z,post,?_⟩
  have gap := mate.cap.mp ((mate.iff met.2.2.1).mpr met.2.2.2)
  have delta : (Cove.name u'.bare (f'.mapPayload Prod.fst)).input-
      (Cove.name u.bare (f.mapPayload Prod.fst)).output=headAt (Wire.bare z) := by
    change headAt u'.bare-endAt u.bare (f.mapPayload Prod.fst)=_
    rw [pre,Wire.bare_append,Wire.bare_append,head_advance,head_advance]
    change headAt u.bare+headAt (Wire.bare f.emit)+_-(headAt u.bare+f.writing.length)=_
    simp [headAt]
  rw [delta] at gap
  exact gap

end PortRight
end
end GSH.Mixed.Cold

