module

public import GSH.Mixed.FreeLate
public import GSH.Mixed.CurrentCache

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

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}

/-- If a run of genuine visits since r has no general payments, the
rewritten history used at the opening also has no inserted intermediate
payments strictly after r. A general visit at r itself is allowed. -/
theorem Enrolled.clean (h : Enrolled J E S w t)
    (past : ∀ k, r<k → ¬Paid w k) (m : Nat) (after : r<m) :
    ¬Paid (S.script t) m := by
  induction h with
  | start => exact clear_tag _
  | @paid S w t i j d e z o ih =>
    have k : ∀ m, Paid (actual w (t.take j) d.plan) m ↔
        Paid w m ∨ m=headAt w+headAt (t.take j) ∧ d.plan.aim.general :=
      fun _ => actual_paid (z.1.ordinary o).1.2 (z.1.grows o)
    by_cases gen : d.plan.aim.general
    · have lim : headAt w+headAt (t.take j)≤r :=
        Nat.le_of_not_gt (fun n => past _ n ((k _).mpr (.inr ⟨rfl,gen⟩)))
      rw [e.held.length] at lim
      intro mark
      rw [script,attach,full] at mark
      have a : m≤(S.advance F t j d.plan).first := mark.bounds.2
      rw [advance_first] at a
      exact Nat.not_le_of_gt after (Nat.le_trans a lim)

    have same : (S.advance F t j d.plan).script (t.drop j)=S.script t := by
      simp only [script,advance,Mandate.entered,ite_eq_right gen,attach,
        List.append_assoc,←plain_add,List.take_append_drop]
    rw [same]
    exact ih (fun i e h => past _ e ((k _).mpr (.inl h)))

theorem occupied (h : F.readPost (erase v) i=some entry) :
    Attend (F.changed v) i := by
  obtain ⟨_,valid,post,_⟩ := Almanac.post_valid h
  have a := Line.marked _ _ valid post
  exact Orbit.post ⟨valid,a⟩ ((Journal.post ..).mpr (.inl post))
    ((search _ _ _).least _ (Nat.zero_le _) valid a)

namespace Phase
variable (h : Phase J E v S w t)
include h

theorem untagged_from (past : ∀ i, r<i → i≤S.first → ¬Paid v i)
    (k : Nat) (lo : r<k) : ¬Paid (S.script t) k := by
  apply h.previous.clean _ k lo
  intro i a b
  have up := b.bounds.2
  exact past _ a (h.held.length ▸ up) ((h.later.marked_before up).mpr b)

end Phase

end Dossier
end
end GSH.Mixed.Cold

