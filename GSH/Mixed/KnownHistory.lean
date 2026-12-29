module

public import GSH.Mixed.FreshHistory
public import GSH.Mixed.WarmHistory

@[expose] public section

/-!
Attained register states suffice for reconstructing an exact
operative trajectory. No agreement with the earlier tags in
a different virtual prefix is needed.
-/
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

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

theorem Arrived.history (h : Arrived J E S t)
    (safe : Reserves J) (lower : 0<p.hist) (space : p.hist≤p.L.k)
    (later : S.first≤q)
    (live : Attend (F.changed (S.script t)) q) :
    (∀ j, ¬Paid (S.script t) j) ∨
      KnownWindow (F.line (erase (S.script t))) (F.changed (S.script t)) p.hist q := by
  induction h with
  | start => exact .inl fun _ => clear_tag _
  | @paid S t i j d a z o ih =>
    rw [advance_first] at later
    by_cases gen : d.plan.aim.general
    · refine .inr ((z.1.new_window gen a safe lower space).following ?_ live later)
      intro l old mark
      rw [script,attach,full] at mark
      have y : l≤(S.advance F t j d.plan).first := mark.bounds.2
      rw [advance_first] at y
      omega
    have same : (S.advance F t j d.plan).script (t.drop j)=S.script t := by
      simp only [script,advance,Mandate.entered,ite_eq_right gen,attach,
        List.append_assoc,←plain_add,List.take_append_drop]
    rw [same] at live ⊢
    exact ih (Nat.le_trans (Nat.le_of_lt (z.1.ordinary o).2.1) later) live

theorem Arrived.window (h : Arrived J E S t)
    (safe : Reserves J) (lower : 0<p.hist) (space : p.hist≤p.L.k)
    (later : S.first≤q)
    (live : Attend (F.changed (S.script t)) q)
    (age : p.hist<block (F.changed (S.script t)) q) :
    KnownWindow (F.line (erase (S.script t))) (F.changed (S.script t)) p.hist q :=
  (h.history safe lower space later live).elim
    (fun no => KnownWindow.last lower live age fun i _ pay => (no i pay).elim) id

end Dossier
end
end GSH.Mixed.Cold

