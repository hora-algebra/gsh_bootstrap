module

public import GSH.Mixed.FreeSeat

@[expose] public section

/-!
All legal landings on the indicated free prescription use
the same continuation value. They may disagree in their whole
earlier marked history and every earlier application.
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

variable {action : HAction p M V}
namespace FreeSeat
variable (h : FreeSeat J E v q S w x i j action)
include h

theorem visit : Attend (F.changed (S.script (x++rest v q))) q := h.route.right.last

theorem outlook (typed : Archive.Typed E) (pilot : Calibrated E)
    (time : E.radius+1≤p.hist) (size : 22≤p.hist)
    (written : S₁.start.past=action.history) (first : S₁.first=q)
    (prior_eq : erase S₁.past=prior v q)
    (new : Journey (F.line (erase v)) (F.changed (S₁.script (rest v q))) p.hist i j q) :
    Outlook E S x S₁ (rest v q) := by
  have text : erase (S₁.script (rest v q))=erase v := by
    rw [script,attach,erase_add,returns,prior_eq,prior_rest]
  have coupled : Coupled F S₁.first (S.script (x++rest v q)) (S₁.script (rest v q)) := by
    rw [first]
    refine ⟨h.phase.word.symm.trans text.symm,.inr ⟨h.visit,new.right.last⟩,?_⟩
    intro l high
    rw [script,attach,full,script,attach,full]
    exact ⟨fun e => (Nat.not_le_of_gt (Nat.lt_of_le_of_lt h.after high) e.bounds.2).elim,
      fun e => (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_of_eq first) high) e.bounds.2).elim⟩
  have old := h.phase.reached.valid
  have clear : seals x=0 := by simpa using h.at_gap.clear h.phase.reached.one
  have run : Passage F S x S₁ (rest v q) := ⟨old,clear,h.canonical,coupled⟩
  apply run.captured typed pilot
  · rw [first] at coupled ⊢
    rw [h.phase.word] at new
    have e := h.route
    rw [h.phase.word] at e
    exact e.warm new coupled old time size
  · rw [first];exact h.clean
  rw [first,written]
  exact h.forecast

theorem value (typed : Archive.Typed E) (pilot : Calibrated E)
    (time : E.radius+1≤p.hist) (size : 22≤p.hist)
    (laws : Laws T) (res : Reserves J) (age : p.hist≤p.L.k)
    (written : S₁.start=⟨action.history,none⟩) (first : S₁.first=q)
    (prior_eq : erase S₁.past=prior v q)
    (new : Journey (F.line (erase v)) (F.changed (S₁.script (rest v q))) p.hist i j q)
    (y : V) :
    S.value J E (x++rest v q) y=S₁.value J E (rest v q) (T.act y (Tape.prod T x)) :=
  (h.outlook typed pilot time size (by rw [written]) first prior_eq new).free_value
    laws res age (by rw [written]) h.free y


end FreeSeat

end Dossier
end
end GSH.Mixed.Cold

