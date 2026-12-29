module

public import GSH.Mixed.Concurrency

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


structure Damage (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (Θ η u : Nat)
    (S : RegisterState α M V D₀ b Aux g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (q i : Nat) : Prop where
  phase : Phase J E v S w t
  quiet : S.Quiet J E t q
  hazard : S.Hazard J E t Θ η (E.beat S.past t q) i
  time : block (F.changed v) (S.position t q)=u
  begin : E.beat S.past t q+block (F.changed v) S.first ≤ u+E.beat S.past t 0
  limit : u+E.beat S.past t 0 ≤ E.beat S.past t q+block (F.changed v) S.first+1

def Event (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (Θ η u : Nat) :=
  ∃ S w t q i, Damage J E v Θ η u S w t q i

def Fire (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (Θ η u : Nat) :=
  ∃ m, Event J E v Θ η m ∧ m≤u ∧ u≤m+Θ

/-- Zero-based translation at appointments including an incoming hit. -/
def unsafeAt (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (Θ η u : Nat) :=
  Fire J E v Θ η (u+1)

def markedAt (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d) (u : Nat) :=
  ∃ q, Paid v q ∧ block (F.changed v) q=u+1

theorem Occurs.event (h : Occurs J E v q) :
    Event J E v Θ η (block (F.changed v) q) := by
  obtain ⟨S,w,t,i,j,d,h,l,b,rfl⟩ := h
  have o := l.1.real_target b
  have f := h.span_count l o
  have y : S.first≤S.position t j := Nat.le_of_lt (l.1.ordinary o).2.1
  have m : block (F.changed v) S.first≤block (F.changed v) (S.position t j) :=
    Line.label_mono _ y
  have n := E.steady S.past t (Nat.zero_le j)
  have r : E.beat S.past t 0=block (F.changed (S.script t)) S.first :=
    beat_read E h.reached.valid 0
  refine ⟨S,w,t,j,i,h,l.2,l.1.hazard b (Nat.sub_le _ _) (Nat.le_add_right _ _)
    (Nat.le_refl _),rfl,?_,?_⟩ <;>
    unfold elapsed at f <;>
    rw [←beat_read E h.reached.valid j,←r] at f <;>
    split at f <;> omega

theorem Located.event (l : Located J E v q S w x)
    (h : S.Hazard J E (x++rest v q) Θ η (E.beat S.past (x++rest v q) x.length) i) :
    Event J E v Θ η (block (F.changed v) q) := by

  have a := l.aged l.after (Nat.le_refl _)
  refine ⟨S,w,x++rest v q,x.length,i,l.phase,l.waiting.quiet.down (Nat.le_add_right _ _),
    h,by rw [l.stamp],?_,?_⟩ <;>
      rw [beat_read E l.phase.reached.valid,beat_read E l.phase.reached.valid,l.stamp] <;>
      have f : S.position (x++rest v q) 0=S.first := rfl <;> rw [f] <;> omega

end Dossier
end
end GSH.Mixed.Cold

