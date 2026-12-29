module

public import GSH.Mixed.Geom.BroadWire
public import GSH.Mixed.Geom.RegisteredV
public import GSH.Mixed.Geom.RoleDebit

@[expose] public section

/-! An actually completed record survives prefix shortening at its
own output, including the case when that output is the last seal. -/
set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}


open Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {d b₀ : Nat} {Aux : Type}
  {D : GSH.Beacon.Ports U d}
  {H : Almanac T R s C L (Record D M V b₀ Aux)}
  {P Q Z W X : Incidence.Program A M V D b₀ Aux g.d}
  {a₀ c₀ : PortRef A M V D b₀ Aux g.d}


theorem extend_port (h : a₀.Known L P) (Q : Incidence.Program A M V D b₀ Aux g.d) :
    a₀.Known L (P++Q) := by
  obtain ⟨u,f,v,o,x,y,z⟩ := h
  exact ⟨u,f,v++Q,⟨by rw [o.text,List.append_assoc],o.active,o.valid⟩,x,y,z⟩

theorem short_port (h : a₀.Known L (P++Q)) (old : WellFormed L P)
    (new : WellFormed L Q) (pos : 0<L) (before : a₀.output≤headAt P) :
    a₀.Known L P := by
  obtain ⟨v,out⟩ := Fixture.Cove.completed h
  rcases out.split with ⟨w,e,_⟩|e
  · obtain ⟨c,k,eq,_⟩ := Fixture.Cove.recorded old e h.long.2.2
    rw [h.same (extend_port k Q) pos eq.symm]
    exact k
  have := e.active_after new h.long.2.2
  unfold headAt width at *
  omega

theorem short_alone (h : a₀.Alone L (P++Q)) (old : WellFormed L P)
    (new : WellFormed L Q) (pos : 0<L) (before : a₀.output≤headAt P) :
    a₀.Alone L P := by
  have keep := short_port h.1.1 old new pos before
  refine ⟨⟨keep,?_⟩,?_⟩
  · rintro ⟨z,k⟩
    exact h.1.2 ⟨z,extend_port k.1 Q,h.1.1,k.2.2⟩
  rintro ⟨z,k⟩
  exact h.2 ⟨z,h.1.1,extend_port k.2.1 Q,k.2.2⟩

theorem below_halt (fin : H.Final) (yes : a₀.Known L P) :
    a₀.haltAt s≤(H.line P).bound := by
  change _≤H.stop P
  rw [fin]
  have := yes.long
  have := yes.halt H.space
  by_cases close : ∃ u f, Closes L P u f
  · obtain ⟨u,f,h⟩ := close
    let y := Fixture.Cove.name u f
    have z : y.Known L P := Fixture.Cove.known (Geom.Kind.active h.hard)
      h.valid (v:=[]) (by rw [List.append_nil];exact h.ending)
    have endAt : y.output=headAt P := by rw [h.ending];exact (Fixture.Cove.width_advance ..).symm
    rw [lastBound.last h]
    change _≤y.haltAt s
    by_cases eq : a₀.output=y.output
    · rw [yes.same z H.length_pos eq];exact Nat.le_refl _
    have := yes.apart z (by omega)
    have := z.halt H.space
    omega
  rw [lastBound.whole _ close]
  omega

end
end GSH.Relocation

