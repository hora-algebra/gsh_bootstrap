module

public import GSH.Mixed.Real

@[expose] public section

/-!
Comparing a single payment opportunity on a restored entry
without assuming the old trajectory could have chosen the
new continuation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D K U V J P : Type} {d : Nat} {p : Param} {T : Action α M V}

theorem Register.exact {L : Limits} (f : K → Goal) (r : Register L K) :
    Register.capture L (Register.reveal f r)=r := by
  funext i
  unfold capture reveal
  simp only [dite_eq_left i.isLt,Fin.eta]
  cases r i <;> rfl

namespace Agenda
variable (G : Agenda T p D K U J d) (W : Preset α M D P d)
variable {s : Task α M D P U d} {a : Tape K}
variable {t x y : Geom.Tape α M D d} {i n : Nat}

def context (s : Task α M D P U d) :=
  (G.opened s).prefixUsed++s.front.bare

def previous (m : TaskSeat α M D P U K d) :
    Resume (Geom.Symbol α M D d) (Entry p.L K U) :=
  (G.current m,(G.opened m.state).prefixUsed)

theorem resumed (m : TaskSeat α M D P U K d) (w : Geom.Tape α M D d)
    (r : m.state.origin=.inr w) :
    G.previous m=G.round.seat w m.state.front.bare := by
  apply Prod.ext
  · apply Prod.ext
    · simp [previous,current,opened,r,openAt]
    · simp [previous,current,opened,r,openAt,reserve,fresh,Register.exact]
  · simp [previous,opened,r,openAt]

theorem current_sound (m : TaskSeat α M D P U K d) (w : Geom.Tape α M D d)
    (r : m.state.origin=.inr w) : G.sound m := by

  unfold sound opened
  rw [r]
  exact Register.writes _ _

theorem calculate (h : G.sound ⟨s,a⟩) (n : Nat) (positive : 0<n) :
    (G.desk W).focus ⟨s,a⟩ n =
      (G.focus (G.current ⟨s,a⟩) (G.context s) ((G.opened s).prefixUsed.length+n)).map
        (GSH.Pay.push (fun _ => Sum.inl)) := by
  unfold focus
  rw [G.read h]
  exact (G.uncut (G.opened s) s.front.bare).election p.L (G.opened s).reserved a
    Sum.inl (x:=(G.opened s).prefixUsed) (t:=s.front.bare) (fun _ _ => rfl)
      (G.placed _ _) n positive

theorem ends :
    ((G.real W).page s).ends i ↔
    ((G.poll (G.opened s).body (G.context s)).request i).order.command.mode=Mode.terminalV :=
  (G.uncut (G.opened s) s.front.bare).through _ _ _ _ _

theorem ask (h : s.front.bare=x++y) :
    (G.desk W).fields ⟨s,a⟩ x.length=
      G.query (G.current ⟨s,a⟩) ((G.opened s).prefixUsed++x) y := by
  change G.center _ _=_
  unfold center
  dsimp only
  rw [h,List.take_left,List.drop_left]

theorem exact_load (h : s.front.bare=x++y) :
    G.poll (G.current ⟨s,a⟩).1 ((G.opened s).prefixUsed++x++y)=
      G.poll (G.opened s).body (G.context s) := by
  unfold context
  rw [h,List.append_assoc]
  rfl

end Agenda
end
end GSH.Mixed.Hot

