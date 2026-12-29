module

public import GSH.Mixed.KnownHistory
public import GSH.Mixed.AtTime

@[expose] public section

/-!
A late actual checkpoint has a full recoverable history, even
when its operative predecessor sequence was already synthetic.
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

theorem Enrolled.untagged (h : Enrolled J E S w t)
    (free : ∀ j, ¬Paid (S.script t) j) : S.past=w := by
  induction h with
  | start => rfl
  | @paid S w t i j d _ z o ih =>
    by_cases gen : d.plan.aim.general
    · exfalso
      apply free (S.position t j)
      rw [script,attach,full,advance,Mandate.entered,ite_eq_left gen]
      exact Almanac.paid_rebuild _ (z.1.ordinary o).1.2 (z.1.grows o)
    have same : (S.advance F t j d.plan).script (t.drop j)=S.script t := by
      simp only [script,advance,Mandate.entered,ite_eq_right gen,attach,
        List.append_assoc,←plain_add,List.take_append_drop]
    rw [same] at free
    simp only [advance,Mandate.entered,ite_eq_right gen,ih free,actual]

theorem Located.window (h : Located J E v q S w x)
    (safe : Reserves J) (lower : 0<p.hist) (space : p.hist≤p.L.k)
    (live : Attend (F.changed v) q)
    (age : p.hist<block (F.changed v) q) :
    KnownWindow (F.line (erase v)) (F.changed (S.script (x++rest v q))) p.hist q := by
  rw [h.phase.word]
  have a := h.present live
  rcases h.phase.reached.history safe lower space h.after a with no|u
  · have b := h.phase.start_block
    rw [←h.phase.previous.untagged no] at b
    have c := h.aged h.after (Nat.le_refl _)
    change block (F.changed (S.script _)) S.first=_ at b
    have u : p.hist<block (F.changed (S.script (x++rest v q))) q := by omega
    exact KnownWindow.last lower a u fun i _ p => (no i p).elim
  exact u


end Dossier
end
end GSH.Mixed.Cold

