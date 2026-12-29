module

public import GSH.Mixed.Undisputed

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


theorem Granted.sent (h : S.Granted J E t i j d₀) (cover : Covered J E A) :
    let current := ((J.press E A phi).agenda.poll (S.written A).1 t).request i
    current.correction=d₀.amount ∧ current.order.command.mode=d₀.plan.mode := by
  let e := cover.twin (phi:=phi) (w:=S.past) (u:=S.start) (t:=t)
  refine ⟨(e.charge i).trans ?_,?_⟩
  · rw [Dispatching.charge h.applied];rfl
  apply Eq.trans (congrArg (fun a => a.command.mode) (e.offer i))
  rw [Dispatching.charge h.applied];rfl

theorem Granted.triggered (h : S.Granted J E (x++y) i x.length d₀)
    (cover : Covered J E A) (single : One (x++y)) :
    (J.press E A phi).agenda.round.step (S.written A) x y=
      ⟨if d₀.plan.mode=Pay.Mode.terminalV then none
         else some ((S.advance F (x++y) x.length d₀.plan).written A),
       phi (S.written A) x y,d₀.amount⟩ := by
  let G := (J.press E A phi).agenda
  have e : G.focus (S.written A) (x++y) x.length=
      some (i,S.outcome A F (x++y) x.length d₀.plan) :=
    (marked cover single).mpr ⟨_,h,rfl⟩

  change G.output _ _ _ (G.focus _ _ _)=_
  rw [e]
  simp only [Hot.Agenda.output,Hot.Agenda.remedy]
  obtain ⟨k,m⟩ := h.sent (phi:=phi) cover
  rw [k,m]
  split
  · rfl
  next o => rw [restart_outcome o];rfl

theorem Quiet.empty (h : S.Quiet J E (x++y) (x.length+1))
    (cover : Covered J E A) (single : One (x++y)) :
    (J.press E A phi).agenda.round.step (S.written A) x y=
     ⟨none,phi (S.written A) x y,if y=[] then J.balance S.past (x++y) else T.zero⟩ := by
  let G := (J.press E A phi).agenda
  have e : G.focus (S.written A) (x++y) x.length=none :=
    (quiet_iff cover single).mpr h x.length (Nat.lt_succ_self _)
  change G.output _ _ _ (G.focus _ _ _)=_
  rw [e]
  simp only [Hot.Agenda.output,Hot.Agenda.idle]
  have k : (G.poll (S.written A).1 (x++y)).defaultCharge=J.balance S.past (x++y) :=
    cover.closes
  rw [k]
  rfl


end Dossier
end
end GSH.Mixed.Cold

