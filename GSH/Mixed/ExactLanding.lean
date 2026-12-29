module

public import GSH.Mixed.HighAdvance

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

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {action : HAction p M V}

theorem highAdvance_journey (cut : Canonical x)
    (valid : Almanac.permitted L (S.script (x++t)))
    (rank : RankTrace (F.line (erase (S.script (x++t)))) s.δ action.history.recent
      S.first i j (S.first+headAt x)) (k r : Nat) :
    Journey (F.line (erase (S.script (x++t))))
      (F.changed ((S.highAdvance F action k r x t).script t)) p.hist i j (S.first+headAt x) := by
  obtain ⟨a,c,d,rfl,rfl,rfl,e⟩ := rank.decode valid cut
  rw [script,script,highAdvance_past]
  exact e.journey

namespace FreeSeat
variable (h : FreeSeat J E v q S w x i j action)
include h

theorem reach (ok : erase S₁.past++y=prior v q) :
    S₁.first+headAt y=q := by
  rw [first,←erase_head,←head_advance,ok]
  exact head_index_of_le h.in_text

theorem entered (ok : erase S₁.past++y=prior v q) (cut : Canonical y)
    (early : S₁.first<i) (k r : Nat) :
    Journey (F.line (erase v))
      (F.changed ((S₁.highAdvance F action k r y (rest v q)).script (rest v q)))
      p.hist i j q := by
  have len := h.reach ok
  have same : erase (S₁.script (y++rest v q))=erase v := by
    rw [script,attach,erase_add,returns,←List.append_assoc,ok,prior_rest]
  have perm : Almanac.permitted L (S₁.script (y++rest v q)) := by
    rw [Almanac.permitted,same,h.phase.word]
    exact h.phase.reached.valid
  have trace := h.ranks S₁.first early
  rw [←len,←same] at trace
  have a := highAdvance_journey (action:=action) cut perm trace k r
  rw [len,same] at a
  exact a


theorem landing (ok : erase S₁.past++y=prior v q) (cut : Canonical y)
    (early : S₁.first<i) (k r : Nat) (typed : Archive.Typed E) (pilot : Calibrated E)
    (time : E.radius+1≤p.hist) (size : 22≤p.hist)
    (laws : Laws T) (res : Reserves J) (age : p.hist≤p.L.k) (e : V) :
    S.value J E (x++rest v q) e=(S₁.highAdvance F action k r y (rest v q)).value
      J E (rest v q) (T.act e (Tape.prod T x)) := by
  refine h.value typed pilot time size laws res age (highAdvance_start h.noPost) ?_
    (highAdvance_text.trans ok) (h.entered ok cut early k r) e
  rw [first,←erase_head,highAdvance_text,head_advance,erase_head]
  exact h.reach ok

end FreeSeat

end Dossier
end
end GSH.Mixed.Cold

