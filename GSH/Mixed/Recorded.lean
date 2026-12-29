module

public import GSH.Mixed.FinalLedger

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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


namespace Accounted

theorem text (u : Accounted J E v S w t) : erase v=erase (attach w t) := by
  induction u with
  | idle _ e | ending _ _ e => rw [e]
  | step _ _ _ ih =>
    rw [ih]
    simp only [attach,erase_add,actual_erase,returns,List.append_assoc,List.take_append_drop]

theorem marked_before (u : Accounted J E v S w t) (left : i≤headAt w) :
    Paid v i ↔ Paid w i := by
  induction u with
  | idle _ e | ending _ _ e => rw [e,attach,full]
  | step _ _ _ ih =>
    rw [ih (by rw [actual_head];omega)]
    unfold actual
    split
    · exact Journal.past left
    rw [attach,full]

theorem marked_through (u : Accounted J E v S w t)
    (held : Held F S w t) (quiet : S.Quiet J E t (q+1))
    (left : i≤S.position t q) : Paid v i ↔ Paid w i := by
  cases u with
  | idle _ e | ending _ _ e => rw [e,attach,full]
  | @step _ _ _ k j d h o b =>
    have l : i<headAt w+headAt (t.take j) := by
      rw [held.length]
      exact Nat.lt_of_le_of_lt left (point_strict _ (h.1.ordinary o).1
        (Nat.le_of_not_gt (quiet h.1)))

    rw [b.marked_before (by rw [actual_head];omega),actual_paid (h.1.ordinary o).1.2 (h.1.grows o)]
    exact ⟨fun e => e.elim id (fun z => False.elim ((Nat.ne_of_lt l) z.1)),Or.inl⟩

theorem marked_hit (u : Accounted J E v S w t)
    (held : Held F S w t) (k : S.Due J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    Paid v (S.position t j) ↔ d₀.plan.aim.general := by
  have h : headAt w+headAt (t.take j)=S.position t j := by rw [held.length];rfl
  have p : ¬Paid w (S.position t j) :=
    fun e => (Nat.not_le_of_gt (k.1.ordinary o).2.1) (held.length ▸ e.bounds.2)
  rw [(u.resume k o).marked_before (by rw [actual_head,h];exact Nat.le_refl _),
    actual_paid (k.1.ordinary o).1.2 (k.1.grows o),h]
  simp [p]

theorem uncovered (u : Accounted J E v S w t)
    (held : Held F S w t) (quiet : S.Quiet J E t (q+1))
    (left : i≤S.position t q) (valid : i<(F.changed (S.script t)).bound) :
    (F.changed (attach w t)).Exposed (F.changed v) i := by

  rw [held.link.stop] at valid
  unfold Almanac.changed
  rw [u.text]
  refine Journal.exposed ⟨valid,valid,fun _ _ => rfl,fun _ _ => rfl,
    fun _ => .inl rfl,rfl⟩ ?_
  intro m early
  rw [attach,full]
  exact (u.marked_through held quiet (Nat.le_trans early left)).symm

end Accounted

end Dossier
end
end GSH.Mixed.Cold

