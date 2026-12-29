module

public import GSH.Mixed.Rewarded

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


inductive Arrived (J : Dispatching F) (E : Ledger F) :
    RegisterState α M V D₀ b Aux g.d →
    Incidence.Program α M V D₀ b Aux g.d → Prop where
  | start {t : Incidence.Program α M V D₀ b Aux g.d} :
      Segment L t → Arrived J E (initial α M V _ _ p) t
  | paid {S : RegisterState α M V D₀ b Aux g.d} {t : Incidence.Program α M V D₀ b Aux g.d}
      {i j : Nat} {d₀ : Bid p M V} : Arrived J E S t → S.Due J E t i j d₀ →
      d₀.plan.mode≠Pay.Mode.terminalV →
      Arrived J E (S.advance F t j d₀.plan) (t.drop j)

namespace Arrived

theorem paid_split (e : Arrived J E S (x++y))
    (h : S.Due J E (x++y) i x.length d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    Arrived J E (S.advance F (x++y) x.length d₀.plan) y := by
  simpa only [List.drop_left] using e.paid h o

theorem segment (e : Arrived J E S t) : Segment L (erase S.past++t) := by
  induction e with
  | start h => exact h
  | paid _ _ _ ih => rw [advance_erase,List.append_assoc,List.take_append_drop];exact ih

theorem one (e : Arrived J E S t) : One t := by
  rintro ⟨u,v,k,h,l⟩
  apply e.segment.2
  exact ⟨_,_,by rw [k,←List.append_assoc],by rw [seals_append];omega,l⟩

theorem clear (e : Arrived J E S t) : seals (erase S.past)=0 := by
  induction e with
  | start => rfl
  | paid k u o h =>
    rw [advance_erase,seals_append,h,(u.1.ordinary o).1.clear k.one]

theorem valid (e : Arrived J E S t) : Almanac.permitted L (S.script t) := by
  simpa only [Almanac.permitted,script,attach,erase_add,returns] using e.segment.1

theorem at_stage (e : Arrived J E S t) (cover : Covered J E A) :
    (J.press E A phi).agenda.Born L (erase S.past) t (S.written A) := by
  induction e with
  | start h => exact Agenda.Born.start h
  | @paid S t i j d k h o ih =>
    have q := h.1.positive
    have u : (J.press E A phi).agenda.Quiet (S.written A) t j :=
      (quiet_iff cover k.one).mpr h.2
    have v := (marked cover k.one (phi:=phi)).mpr ⟨_,h.1,rfl⟩
    have a : ¬(J.press E A phi).agenda.Terminal (S.written A) t i :=
      fun b => o ((h.1.sent (phi:=phi) cover).2.symm.trans b)
    rw [advance_erase,←restart_outcome o (A:=A)]
    apply Agenda.Born.application (x:=t.take j) (i:=i)
    · rw [List.take_append_drop];exact ih
    · rw [List.take_append_drop,List.length_take,Nat.min_eq_left q.2];exact u
    · rw [List.take_append_drop,List.length_take,Nat.min_eq_left q.2];exact v
    rw [List.take_append_drop];exact a

end Arrived

theorem Quiet.stable (h : S.Quiet J E (x++y) (x.length+1))
    (cover : Covered J E A) (one : One (x++y)) :
    (J.press E A phi).agenda.round.Stable (S.written A) x y := by
  intro l r e _
  have k := (quiet_iff (phi:=phi) cover one).mpr h l.length
    (by rw [e,List.length_append];omega)
  rw [e,List.append_assoc] at k
  simp only [Agenda.round,k,Agenda.output]

theorem Quiet.judged (h : S.Quiet J E (x++y) x.length)
    (cover : Covered J E A) (one : One (x++y))
    (a : (J.press E A phi).agenda.round.Opens t (x++y) (S.written A))
    (ne : x≠[]) :
    let D := (J.press E A phi).agenda.round
    D.answer (t++x) y=some (D.step (S.written A) x y) ∧
    ∀ u, (D.step (S.written A) x y).fresh=some u → D.Opens (t++x) y u := by
  induction x using Round.snoc with
  | nil => contradiction
  | append_singleton x d _ =>
    simp only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,
      List.singleton_append] at one h
    exact Round.judged (h.stable cover one) a

end Dossier
end
end GSH.Mixed.Cold

