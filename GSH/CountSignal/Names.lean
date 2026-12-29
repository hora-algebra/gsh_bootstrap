module

public import GSH.CountSupply.Available

@[expose] public section

/-!
On a physical left and right the declared nominal index of
the high offer determines the reporting stage. Every active
forecast is verified. Every plain calibration is literal.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}

theorem Clean.onActive (v : M.Clean t) (u : M.plain t=false) :
    ∃ i : M.A, t=M.kit.a.onA i := by
  obtain ⟨j,i⟩ := t
  have e : j=0 := v.stage.trans ((p.stageEq _).mpr u)
  subst j
  exact ⟨i,rfl⟩

theorem Clean.onPlain (v : M.Clean t) (u : M.plain t=true) :
    ∃ i : M.F, t=M.kit.a.onF i := by
  obtain ⟨j,i⟩ := t
  have e : j=1 := v.stage.trans (by change (if M.plain ⟨j,i⟩ then 1 else 0)=1;rw [u];rfl)
  subst j
  exact ⟨i,rfl⟩

theorem target {t : M.A} (u : M.name (M.kit.a.onA t)=.inr h) :
    M.kit.p.target t=some (p.tag h) := by
  rw [LowPulse.Keys.target,M.kit.high]
  change p.origin (M.name (M.kit.a.onA t))=_
  rw [u];rfl

theorem typed {t : M.A} (u : M.name (M.kit.a.onA t)=.inl (d,e)) :
    M.kit.p.target t=none := by
  rw [LowPulse.Keys.target,M.kit.high]
  change p.origin (M.name (M.kit.a.onA t))=_
  rw [u];rfl

theorem pad {t : M.F} (u : M.name (M.kit.a.onF t)=.inr h)
    (v : M.Clean (M.kit.a.onF t)) :
    M.layout.pad (M.kit.a.onF t)=p.adjust h (M.ξ (M.kit.a.onF t)) := by
  rw [M.kit.paid]
  change Ticket.trim p (M.name (M.kit.a.onF t)) (M.data (M.kit.a.onF t))=_
  rw [u,Ticket.trim]
  exact ite_eq_left (v.shift u).1

theorem inactive (u : M.name t=.inl (d,e)) : M.plain t=false := by
  rw [plain,u];rfl

theorem state (u : M.name t=.inr h) :
    M.plain t=p.plain (p.tag h) := by rw [plain,u];rfl

theorem mode_of_tag (u : M.name t=.inr h) (e : p.plain (p.tag h)=false) :
    M.plain t=false := (state u).trans e

theorem Left.informed (v : M.Left l) (h : M.plain l.tag=false) :
    l.face.u=Core.lower M.s false (M.ξ l.tag) (M.layout.encode l.piece) (M.floor l.tag) := by
  rw [v.amount,head,h]

theorem Right.informed (v : M.Right w) (h : M.plain w.tag=false) :
    w.face.u=Core.upper M.s false (M.η w.tag) (M.layout.encode w.piece) w.nudge := by
  rw [v.amount,tail,h]

theorem Left.idle (v : M.Left l) (h : M.plain l.tag=true) :
    l.face.u=Core.lower M.s true (M.ξ l.tag) (M.layout.encode l.piece) (M.floor l.tag) := by
  rw [v.amount,head,h]

end Machine
end
end GSH.CountClock

