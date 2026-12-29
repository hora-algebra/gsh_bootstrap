module

public import GSH.Mixed.Revision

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

open Almanac

def Snapshot (J : Dispatching F) (E : Ledger F)
    (w v : Journal α M (Record D₀ M V b Aux) g.d) :=
  (∀ t, permitted L (attach w t) ↔ permitted L (attach v t)) ∧
  SingleRead (fun _ i => (i:Int)%U.total) w v ∧
  SingleRead (fun w i => permitted L w ∧ Attend (F.changed w) i) w v ∧
  SingleRead E.announce w v ∧
  PairRead (fun w i j => (E.announce w i).isSlot ∧ E.closeAt w i=j) w v ∧
  PairRead E.obstruction w v ∧
  PairRead J.all w v ∧
  (∀ o, J.Generated o → Dispatching.SameAim (F:=F) w v o) ∧
  SingleRead F.newer w v ∧
  SingleRead (fun w i => J.fallback (erase w) i) w v ∧
  ∀ h : Recent p, Reissue F h w v

namespace Snapshot

theorem regular (J : Dispatching F) (E : Ledger F) (hv : Listed V) :
    Recallable (Snapshot J E) := by
  have ready : Recallable (fun w v : Journal α M (Record D₀ M V b Aux) g.d => ∀ t, permitted L (attach w t) ↔ permitted L (attach v t)) := by
    apply (Recallable.hold F.recorded.regular).keep.strengthen
    exact fun _ _ e t => iff_of_eq (e (Journal.plain t))
  refine ready.and ((Marked.position U.pos).recall.and (F.recorded.attended.recall.and ?_))
  refine E.marked.recall.and (E.arc_slot.recall.and (E.obstruction_arc.recall.and ?_))
  refine J.all_arc.recall.and ((J.generated hv).and (F.newer_marked.recall.and ?_))
  exact J.fallback_marked.erase.recall.and (Recallable.forAll (recent p) (reissue F))

theorem supports (z : ∀ ⦃w v⦄, A.read w=A.read v → Snapshot J E w v) :
    F.Supports A := fun _ _ e => (z e).1

theorem prior (J : Dispatching F) (E : Ledger F) (hv : Listed V)
    (B : AuditCap α M (Record D₀ M V b Aux) g.d) :
    ∃ A : AuditCap α M (Record D₀ M V b Aux) g.d,
      (∀ ⦃w v⦄, A.read w=A.read v → Snapshot J E w v) ∧
      (∀ ⦃w v⦄, A.read w=A.read v → B.View w v) ∧
      (∀ ⦃w v⦄, A.read w=A.read v → A.View w v) := by
  obtain ⟨C,h⟩ := (regular J E hv).and (Recallable.of_view B)
  have e : ∀ {w v}, C.capture.read w=C.capture.read v → C.read w=C.read v := by
    intro w v e
    simp only [Capsule.capture_read] at e
    exact congrFun e C.nil
  refine ⟨C.capture,fun _ _ k => (h (e k)).1,fun _ _ k => (h (e k)).2,?_⟩
  intro w v k
  apply funext
  intro s
  apply funext
  intro i
  have u := congrFun k (s i)
  rw [Capsule.capture_read,Capsule.capture_read] at u
  have act (w : List _) (s : C.capture.State) (i) :
      C.capture.act w s i=C.act w (s i) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change C.add a (C.capture.act w s i)=C.add a _
      rw [ih];rfl
  rw [act,act]
  exact u

end Snapshot
end
end GSH.Mixed.Cold

