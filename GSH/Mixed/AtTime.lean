module

public import GSH.Mixed.JPath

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


theorem Arrived.canonical (h : Arrived J E S t) : Canonical (erase S.past) := by
  induction h with
  | start => exact .inl rfl
  | paid _ k o ih => rw [advance_erase,ih.add];exact (k.1.ordinary o).1.2

def prior (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat) :=
  (erase v).take (index (erase v) q)
def rest (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat) :=
  (erase v).drop (index (erase v) q)

@[simp] theorem prior_rest : prior v q++rest v q=erase v := List.take_append_drop ..

theorem Entire.segment (h : Entire J E v) : Segment L (erase v) :=
  h.reached.segment

theorem Entire.within (h : Entire J E v) (e : q<(F.changed v).bound) :
    q≤headAt (erase v) := by
  have z := F.within _ h.segment.1
  change q<F.stop (erase v) at e
  omega

structure Located (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat)
    (S : RegisterState α M V D₀ b Aux g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  phase : Phase J E v S w (x++rest v q)
  waiting : Waiting J E (prior v q) (rest v q) S x
  live : q<(F.changed v).bound

theorem Entire.locate (h : Entire J E v) (e : q<(F.changed v).bound) :
    ∃ S w x, Located J E v q S w x := by
  have z := FirstGap.valid (h.within e)
  have u : Segment L (prior v q++rest v q) := by rw [prior_rest];exact h.segment
  obtain ⟨S,x,b⟩ := waiting (J:=J) (E:=E) u (z.clear h.segment.2)
  obtain ⟨w,k⟩ := h.entered b.arrived
    (by rw [←List.append_assoc,b.place,prior_rest])
  exact ⟨S,w,x,k,b,e⟩

namespace Located
variable (a : Located J E v q S w x)
include a

theorem in_text : q≤headAt (erase v) := by
  have z : WellFormed L (erase v) := by rw [a.phase.text];exact a.phase.reached.segment.1
  have span := F.within _ z
  have e : q<F.stop (erase v) := a.live
  omega

theorem canonical : Canonical x := by
  have z : Canonical (prior v q) := (FirstGap.valid a.in_text).2
  rw [←a.waiting.place,a.phase.reached.canonical.add] at z
  exact z

theorem at_gap : FirstGap (x++rest v q) x.length :=
  (FirstGap.split ..).mpr a.canonical

theorem stamp : S.position (x++rest v q) x.length=q := by
  have y := show headAt (prior v q)=q from head_index_of_le a.in_text
  rw [←a.waiting.place,head_advance,erase_head] at y
  rw [position,cut,y]

theorem after : S.first≤q :=
  Nat.le_trans (bounds _ _ _).1 (Nat.le_of_eq a.stamp)

theorem present (arrival : Attend (F.changed v) q) :
    Attend (F.changed (S.script (x++rest v q))) q :=
  (a.phase.present a.waiting.quiet a.after (Nat.le_of_eq a.stamp.symm)).mpr arrival

theorem aged (early : S.first≤i) (late : i≤q) :
    block (F.changed (S.script (x++rest v q))) i+block (F.changed v) S.first=
      block (F.changed v) i+block (F.changed (S.script (x++rest v q))) S.first :=
  a.phase.aligned a.waiting.quiet early (by rw [a.stamp];exact late)
    (Nat.lt_of_le_of_lt late a.live)

end Located

end Dossier
end
end GSH.Mixed.Cold

