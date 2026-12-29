module

public import GSH.Mixed.Signaled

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


@[simp] theorem actual_restore (k : z₀.aim.general=false) :
    attach (actual w (t.take j) z₀) (t.drop j)=attach w t := by
  simp [actual,k,attach,List.append_assoc,←plain_add]

theorem Held.move (a : Held F S w t) (h : S.Granted J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    Held F (S.advance F t j d₀.plan) (actual w (t.take j) d₀.plan) (t.drop j) := by
  refine ⟨by rw [advance_erase,actual_erase,a.text],.inr ?_⟩
  rw [advance_first]
  refine ⟨h.applies_hit o,?_⟩
  have l := a.raw (h.ordinary o).2.2
  cases gen : d₀.plan.aim.general with
  | false =>
    obtain ⟨k,_,_,_,x,r⟩ := h.motion o
    rw [actual_restore gen]
    exact (a.attend (bounds _ _ _).1).mp (r.ordinary x gen)
  | true =>
    have e := h.extended o a gen
    rw [Almanac.changed,←e.same]
    exact e.receipt (P:=F.line (erase _)) l

inductive Enrolled (J : Dispatching F) (E : Ledger F) :
    RegisterState α M V D₀ b Aux g.d →
    Journal α M (Record D₀ M V b Aux) g.d →
    Incidence.Program α M V D₀ b Aux g.d → Prop where
  | start {t : Incidence.Program α M V D₀ b Aux g.d} :
      Segment L t → Enrolled J E (initial α M V _ _ p) [] t
  | paid {S : RegisterState α M V D₀ b Aux g.d} {w : Journal α M (Record D₀ M V b Aux) g.d}
      {t : Incidence.Program α M V D₀ b Aux g.d} {i j : Nat} {d₀ : Bid p M V} :
      Enrolled J E S w t → S.Due J E t i j d₀ →
      d₀.plan.mode≠Pay.Mode.terminalV →
      Enrolled J E (S.advance F t j d₀.plan) (actual w (t.take j) d₀.plan) (t.drop j)

theorem Enrolled.arrived (h : Enrolled J E S w t) : Arrived J E S t := by
  induction h with
  | start k => exact .start k
  | paid _ k o ih => exact .paid ih k o

theorem Arrived.enrolled (h : Arrived J E S t) : ∃ w, Enrolled J E S w t := by
  induction h with
  | start k => exact ⟨_,.start k⟩
  | paid _ k o ih =>
    obtain ⟨_,e⟩ := ih
    exact ⟨_,.paid e k o⟩

theorem Enrolled.held (h : Enrolled J E S w t) : Held F S w t := by
  induction h with
  | start => exact ⟨rfl,.inl rfl⟩
  | paid _ u o ih => exact ih.move u.1 o

theorem Enrolled.endClass (h : Enrolled J E S w t) :
    S.first=0 ∧ w=[] ∧ S.past=[] ∨
     0<S.first ∧ Attend (F.changed (S.script t)) S.first ∧ Attend (F.changed (attach w t)) S.first := by
  cases h with
  | start => exact .inl ⟨rfl,rfl,rfl⟩

  | paid h k o =>
    have l := h.held.move k.1 o
    have n := (k.1.ordinary o).2.1
    refine .inr ⟨by rw [advance_first];omega,?_⟩
    have a := (l.attend (Nat.le_refl _))
    rw [advance_first] at a ⊢
    exact ⟨k.1.applies_hit o,a.mp (k.1.applies_hit o)⟩


end Dossier
end
end GSH.Mixed.Cold

