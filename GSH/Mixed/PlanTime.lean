module

public import GSH.Mixed.Names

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

theorem beat_read (E : Ledger F) (ok : Almanac.permitted L (S.script t)) (j : Nat) :
    E.beat S.past t j=block (F.changed (S.script t)) (S.position t j) :=
  ite_eq_left ok

theorem Granted.plan_time (h : S.Granted J E t i j d₀)
    (gen : d₀.plan.aim.general) :
    ∃ k o n r, (J.pages E S.past S.start).draw t i k=some o ∧
      o.plan.aim.target=.general n r ∧
      E.beat S.past t k+n≤E.beat S.past t j ∧
      E.beat S.past t j≤E.beat S.past t k+n+400 := by
  have live := h.valid
  have ordinary := h.real_target gen
  obtain ⟨k,o,x,u,rfl⟩ := h.applied
  have e := u.ord ordinary
  obtain ⟨n,r,v⟩ := general_goal gen
  have d := e.2.2.2.2.1
  change o.plan.aim.target=_ at v
  rw [v] at d
  let P := F.changed (S.script t)
  have name : P.Names s.δ (S.position t k) (S.position t j) ⟨n,r⟩ := d.2
  let z := P.chart.step (S.position t k) n
  have b : Attend P (S.position t k) := e.2.1
  rw [beat_read E live j]
  have p₀ : block P z=E.beat S.past t k+n := by
    obtain ⟨l,f⟩ := b.2
    rw [beat_read E live k]
    exact P.proceed f rfl name.reference_live
  refine ⟨k,o,n,r,x,v,?_,?_⟩
  · rw [←p₀];exact P.label_mono (Nat.le_of_lt name.before)

  have f : Orbit P (S.position t k) z := ⟨name.reference_live,n,rfl⟩
  have c : Attend P z := Orbit.add b f
  have cost : (F.line (erase (S.script t))).clock s.δ (S.position t j)≤
      (F.line (erase (S.script t))).clock s.δ z+2000*s.δ := by
    rw [←Journal.cost _ (S.script t),←Journal.cost _ (S.script t) _ z]
    exact name.maxCost
  rw [←p₀]
  exact delay_cost (t:=t) (F.measured _ live) (Nat.le_of_lt name.before)
    (Nat.le_trans (Nat.le_add_right _ _) f.le) c name.alive cost

end Dossier
end
end GSH.Mixed.Cold

