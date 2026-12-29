module

public import GSH.Mixed.AtTime
public import GSH.Mixed.Records

@[expose] public section

/-! From the physical landing through the low issue, there
is no intervening viable payment. No factual assumption on
the current request or the proposed payload is needed. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}


theorem empty_interval (known : a.Known L (erase w)) (ok : Almanac.permitted L w)
    (lo : a.haltAt s≤i) (hi : i≤a.output) : ¬(F.changed w).site i := by
  obtain ⟨u,f,v,h,e,r,code⟩ := Spot.installed (A:=F.actual _ ok) known
  have before : halt s u f≤i := by
    rw [PortRef.haltAt,←e,←code] at lo
    exact lo
  exact h.void before (by have := h.slot_before.2.2;omega)

structure PortIssue (J : Dispatching F) (E : Ledger F)
    (S : RegisterState A M V D b Aux g.d)
    (t : Incidence.Program A M V D b Aux g.d)
    (a c : PortRef A M V D b Aux g.d) (i : Nat) : Prop where
  at_stage : Arrived J E S t
  opening : a.Own c L (erase (S.script t))
  mark : FirstGap t i
  launch : S.position t i=a.output
  quiet : S.Quiet J E t (i+1)

end Dossier
end
end GSH.Mixed.Cold

