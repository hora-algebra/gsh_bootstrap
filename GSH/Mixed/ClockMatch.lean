module

public import GSH.Mixed.SameBid

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec GSH.Avoider
open scoped Classical
noncomputable section

variable {α M D K Y J V : Type} {d : Nat} {p : Param} {T : Action α M V}
    {F : FrameTimes} {U : Beacon.Tables p} {G : Agenda T p D K Y J d}
    {B C : Booklet p K Y V} {t : Geom.Tape α M D d}
    {i j k m n : Nat} {q : Entry p.L K Y} {u : Y}
    {r : GSH.Pay.Answer K Y}

/-- Two copies of a board. The clocks may disagree by a constant offset.
The admissions may differ, and are checked separately. -/
structure Twin (B C : Booklet p K Y V) : Prop where
  notices : B.notice=C.notice
  size : B.size=C.size
  position : ∀ i, (B.request i).pos=(C.request i).pos
  terminal : ∀ i, (B.request i).terminal=(C.request i).terminal
  general : ∀ i, (B.request i).general=(C.request i).general
  offer : ∀ i, (B.request i).order=(C.request i).order
  charge : ∀ i, (B.request i).correction=(C.request i).correction
  counts : ∀ i, B.clock i+C.clock 0=C.clock i+B.clock 0

namespace Twin
variable (e : Twin B C)
include e

theorem le : B.clock i+m≤B.clock j+n ↔ C.clock i+m≤C.clock j+n := by
  have a := e.counts i
  have b := e.counts j
  omega

theorem early : B.clock i+m≤B.clock j ↔ C.clock i+m≤C.clock j :=
  e.le (n:=0)

theorem late : B.clock i≤B.clock j+n ↔ C.clock i≤C.clock j+n :=
  e.le (m:=0)

theorem same : B.clock i=B.clock j ↔ C.clock i=C.clock j := by
  have a := e.counts i
  have b := e.counts j
  omega

theorem kind : B.kind i=C.kind i := by unfold Booklet.kind;rw [e.notices]

theorem timely :
    (B.episode F U).Timely i ↔ (C.episode F U).Timely i := by
  rw [B.precise,C.precise,e.notices,e.position,e.size,e.kind,e.early,e.terminal,e.late]

theorem rejection :
    B.Reject F U i j ↔ C.Reject F U i j := by
  have exp (i j : Nat) : B.expires i j ↔ C.expires i j := by
    rw [expires,expires,e.notices,Nat.lt_iff_add_one_le,Nat.lt_iff_add_one_le,
      Nat.add_assoc,Nat.add_assoc,e.early]
  simp only [Reject,PastRefusal,WeakRefusal,FutureRefusal,Hidden,WeakNear,
    exempt,sign,e.kind,e.notices,e.terminal,e.general,e.position,e.late,e.same,exp]

theorem wins (p : (B.notice i).present) (h : (B.episode F U).Timely i) :
    (B.episode F U).Wins i ↔ (C.episode F U).Wins i := by
  have p' : (C.notice i).present := e.notices ▸ p
  rw [B.one_check _ _ p h,C.one_check _ _ p' (e.timely.mp h)]
  simp only [e.kind,e.notices,e.terminal,e.position,e.rejection]

theorem legal : (B.page F U).legal t i ↔ (C.page F U).legal t i := by
  unfold Page.legal Page.ends page board
  dsimp only
  rw [e.position]
  have mode : (B.request i).order.command.mode=(C.request i).order.command.mode := by
    rw [e.offer]
  by_cases ending : (C.request i).order.command.mode=Mode.terminalV
  · have first := mode.trans ending
    simp only [first,ending,ite_true]
  · have first : (B.request i).order.command.mode≠Mode.terminalV :=
      fun yes => ending (mode.symm.trans yes)
    simp only [first,ending,ite_false]

end Twin

end
end GSH.Mixed.Hot.Booklet

