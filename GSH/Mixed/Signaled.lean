module

public import GSH.Mixed.Held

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
    {u : Start p M V}  {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


namespace Granted
variable (h : S.Granted J E t i j d₀) (o : d₀.plan.mode≠Pay.Mode.terminalV)
include h o

theorem motion :
    ∃ k, i-1≤k ∧ k<j ∧ FirstGap t k ∧
      Attend (F.changed (S.script t)) (S.position t k) ∧
      d₀.plan.aim.Moves (F.changed (S.script t)) s.δ (S.position t k) (S.position t j) := by
  obtain ⟨k,y,a,m,rfl⟩ := h.applied
  have g := m.ord o
  have u := (J.pages E S.past S.start).order a
  exact ⟨k,u,Nat.lt_of_not_ge fun b => Nat.not_le_of_gt g.2.2.1 (point_order _ _ b),
    m.2.2.1,g.2.1,g.2.2⟩

theorem grows : 0<headAt (t.take j) :=
  Nat.pos_of_ne_zero (by
    have e := (h.ordinary o).2.1
    change headAt S.past<headAt S.past+headAt (t.take j) at e
    omega)

theorem extended (held : Held F S w t) (gen : d₀.plan.aim.general) :
    Extended (attach w t) (attach (actual w (t.take j) d₀.plan) (t.drop j)) (S.position t j) := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (h.ordinary o).2.1,?_,?_⟩
  · simp only [attach,erase_add,returns,actual_erase,List.append_assoc,List.take_append_drop]

  intro l
  simp only [attach,full,actual_paid (h.ordinary o).1.2 (h.grows o),gen,and_true,held.length]
  rfl

theorem applies_hit :
    Attend (F.changed ((S.advance F t j d₀.plan).script (t.drop j))) (S.position t j) := by
  have live := (h.ordinary o).2.2
  by_cases gen : d₀.plan.aim.general
  · have a : Paid ((S.advance F t j d₀.plan).script (t.drop j)) (S.position t j) := by
      rw [script,attach,full,advance,Mandate.entered,ite_eq_left gen]
      exact Almanac.paid_rebuild _ (h.ordinary o).1.2 (h.grows o)
    have l : Alive (F.line (erase ((S.advance F t j d₀.plan).script (t.drop j)))) (S.position t j) :=
      by rw [advance_full];exact live
    exact ⟨l.1,paid_site _ l a⟩
  obtain ⟨_,_,_,_,u,m⟩ := h.motion o
  have e : (S.advance F t j d₀.plan).script (t.drop j)=S.script t := by
    simp only [script,advance,Mandate.entered,ite_eq_right gen,attach,
      List.append_assoc,←plain_add,List.take_append_drop]
  rw [e]
  exact m.ordinary u (Bool.eq_false_iff.mpr gen)

end Granted


end Dossier
end
end GSH.Mixed.Cold

