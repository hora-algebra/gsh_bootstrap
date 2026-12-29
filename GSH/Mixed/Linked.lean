module

public import GSH.Mixed.ThinRun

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

open GSH.Control
variable {Θ η : Nat}


def selection (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (s₀ : Scales) (Θ η : Nat) :=
  Thinning.index s₀ (unsafeAt J E v Θ η) (markedAt F v)

def visits (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d) (live : 0<count (F.changed v))
    (history : Nat → Nat → Option Nat) :=
  path (F.line (erase v)) v live history

variable {s₀ : Scales} {live : 0<count (F.changed v)} {history : Nat → Nat → Option Nat}

theorem Entire.linked (fin : F.Final) (hv : Listed V) (k : Reserves J)
    (h : Entire J E v) (e : Bounds p s₀ Θ η)
    (room : i+j≤(visits F v live history).last) :
    Opportunity.Linked (selection J E v s₀ Θ η) (visits F v live history) i j := by
  apply (h.thin fin hv k e).linked _ _ room
  intro x early z
  exact ⟨_,path.marked.mp z,path.counts early⟩

theorem Entire.accept (fin : F.Final) (hv : Listed V) (k : Reserves J)
    (h : Entire J E v) (e : Bounds p s₀ Θ η)
    (atTime : block (F.changed v) q=i+1) (open' : ¬ (selection J E v s₀ Θ η).Lost i) :
    ¬Fire J E v Θ η (block (F.changed v) q) := by
  rw [atTime]
  exact fun c => open' ((h.thin fin hv k e).lost c)

theorem Located.mature (l : Located J E v q S w x) (h : Entire J E v)
    (ok : ¬Fire J E v Θ η (block (F.changed v) q)) :
    let u := S.script (x++rest v q)
    ∃ r, r≤q ∧ Cold.Pending u r ∧ (r=0 ∨ block (F.changed u) r+(Θ+1)≤block (F.changed u) q) := by
  apply l.fresh h
  intro i il m
  have b : block (F.changed v) i≤block (F.changed v) q := Line.label_mono _ il
  apply Nat.le_of_not_gt
  intro k
  exact ok ⟨_,(h.paid m).event,b,by omega⟩


end Dossier
end
end GSH.Mixed.Cold

