module

public import GSH.Mixed.WatchBridge

@[expose] public section

/-! Application of the prefix forecast to a completed selection. -/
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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {Θ η cut₀ key key₁ x₀ y₀ i₀ rank length₀ : Nat}
namespace Dossier

theorem Mirror.window (z : Mirror J E S t S₁ t' q) (op : Operative J E)
    (res : Reserves J) (span : Θ+(E.times.near+E.times.delay)≤p.L.k)
    (ok : ∀ a, ¬S.Hazard J E t Θ η (block (F.changed (S.script t)) q) a) :
    S₁.FreeWindow J E t' q Θ := by
  intro i l d b gen lo hi
  obtain ⟨role,i,j,k,o,m,a,yes,goal,start,stop⟩ :=
    b.forecast op.typed gen z.target res span lo hi η
  have low := yes.anchor
  rw [←z.same.same_block low,←z.same.same_block (Nat.le_refl _)] at start stop
  have s := yes.smooth z.symm.same op
  rw [←z.base,←z.start,←z.same.same_block (Nat.le_refl _)] at s
  have le : q≤headAt (erase (S.script t)) := z.same.same.lengths.1
  rw [erase_head] at le
  obtain ⟨key,danger⟩ := detected s le op.typed goal start stop
  exact ok key danger

theorem Located.guard (l₀ : Located J E v q S w x)
    (safe : ¬Fire J E v Θ η (block (F.changed v) q)) :
    S.FreeWindow J E (x++rest v q) q Θ := by
  intro i l d b gen _ hi
  apply l₀.free_of_hits safe b gen
  rwa [beat_read E b.valid x.length,l₀.stamp]

theorem Located.smooth_window (l₀ : Located J E v q S w x)
    (z : Mirror J E S (x++rest v q) S₁ t' q) (op : Operative J E)
    (res : Reserves J) (span : Θ+(E.times.near+E.times.delay)≤p.L.k)
    (safe : ¬Fire J E v Θ η (block (F.changed v) q)) :
    S₁.FreeWindow J E t' q Θ := by
  apply z.window (η:=η) op res span
  intro a h₀
  apply safe
  refine ⟨_,l₀.event (i:=a) ?_,Nat.le_refl _,Nat.le_add_right _ _⟩
  rwa [beat_read E l₀.phase.reached.valid,l₀.stamp]

theorem FreeWindow.pending (win : S.FreeWindow J E t q Θ)
    (same : S.position t i=q) (ok : S.Quiet J E t (i+1)) : S.Pending J E t (i+1) := by
  refine ⟨ok,?_⟩
  intro _ k j d h _ gen eq
  rw [poll_start,Nat.add_sub_cancel,beat_read E h.valid i,same] at eq
  exact win h gen (Nat.le_of_eq eq.symm) (Nat.le_trans (Nat.le_of_eq eq) (Nat.le_add_right _ _))


end Dossier
end
end GSH.Mixed.Cold

