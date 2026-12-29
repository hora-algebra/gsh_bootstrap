module

public import GSH.Mixed.SafeTurn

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
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


theorem general_goal {m : Mandate p M V} (h : m.aim.general) :
    ∃ n r, m.aim.target=.general n r := by
  unfold Aim.general at h
  cases e : m.aim.target with
  | general => exact ⟨_,_,rfl⟩
  | orbit | terminal => rw [e] at h;contradiction

theorem Granted.real_target (h : S.Granted J E t i j d₀)
    (gen : d₀.plan.aim.general) : d₀.plan.mode≠Pay.Mode.terminalV := by
  have e := h.applied.valid
  obtain ⟨n,r,v⟩ := general_goal gen
  rw [Ne,Mandate.terminal e,Aim.Ends,v]
  exact nofun

theorem Granted.reference (h : S.Granted J E t i j d₀)
    (gen : d₀.plan.aim.general) :
    let P := F.changed (S.script t)
    ∃ k n r, i-1≤k ∧ k<j ∧ FirstGap t k ∧ Attend P (S.position t k) ∧
      d₀.plan.aim.target=.general n r ∧
      P.Names s.δ (S.position t k) (S.position t j) ⟨n,r⟩ := by
  obtain ⟨k,a,b,l,y,g⟩ := h.motion (h.real_target gen)
  obtain ⟨n,r,v⟩ := general_goal gen
  have d := g.2.2.1
  rw [v] at d
  exact ⟨_,_,_,a,b,l,y,v,d.2⟩


theorem Granted.age (h : S.Granted J E t i j d₀)
    (gen : d₀.plan.aim.general) (a : Arrived J E S t) (k : Reserves J) :
    block (F.changed (S.script t)) (S.position t (i-1))+p.L.k <
      block (F.changed (S.script t)) (S.position t j)+
        (if Attend (F.changed (S.script t)) (S.position t j) then 0 else 1) := by
  let P := F.changed (S.script t)
  obtain ⟨r,n,u,e,_,_,⟨_,_,s₀⟩,m,b⟩ := h.reference gen
  have low := a.reserved k h n u m
  have f : block P (S.position t (i-1))≤block P (S.position t r) :=
    P.label_mono (point_order _ _ e)
  have g : block P (P.chart.step (S.position t r) n)=block P (S.position t r)+n :=
    P.proceed s₀ rfl b.reference_live
  have d := elapsed_pos (P:=P) b.before
  unfold elapsed at d
  exact Nat.lt_of_le_of_lt (Nat.add_le_add f low) (by
    rw [←g];exact Nat.lt_of_sub_pos d)

theorem Phase.general_age (h : Phase J E v S w t) (a : S.Due J E t i j d₀)
    (gen : d₀.plan.aim.general) (k : Reserves J) :
    block (F.changed v) (S.position t (i-1))+p.L.k <
      block (F.changed v) (S.position t j) := by
  have o := a.1.real_target gen
  have l : i-1<j := by
    have := a.1.present
    have := a.1.positive
    omega
  have pos := h.actual_visit a o
  have before := a.1.age gen h.reached k
  have old := h.aligned (a.2.down l) (i:=S.position t (i-1))
    (Nat.le_add_right _ _) (Nat.le_refl _)
    (Nat.lt_of_le_of_lt (point_order _ _ (Nat.le_of_lt l)) pos.1)
  have span := h.span_count a o
  have earn : block (F.changed v) S.first≤block (F.changed v) (S.position t j) :=
    (F.changed v).label_mono (Nat.le_of_lt (a.1.ordinary o).2.1)
  have earn' : block (F.changed (S.script t)) S.first≤
      block (F.changed (S.script t)) (S.position t (i-1)) :=
    Line.label_mono _ (Nat.le_add_right _ _)
  unfold elapsed at span
  omega

end Dossier
end
end GSH.Mixed.Cold

