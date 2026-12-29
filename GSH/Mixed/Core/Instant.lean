module

public import GSH.Mixed.Core.Disclosure
public import GSH.Mixed.Core.Transfer

@[expose] public section

/-!
Local chronology on ordinary arrivals. Two continuations may order
their potential applications differently and make unrelated future
payments. The comparison uses the current site's interrogations only,
including access to an installed row even when its age is small.
-/
set_option autoImplicit false
namespace GSH.Control.Episode

variable {I R C : Type} {E F : Episode I} {t lag : Nat}

/-- R and C can include the requisite capped ages and position
residues. A column is common on a completed block, or immediately
on a low. A current high's unresolved judgment is deliberately
absent. -/
structure Readings (E F : Episode I) (R C : Type) (t lag : Nat) where
  positive : 0 < lag
  near : E.K = F.K
  time : E.block t = F.block t
  opened : ∀ j, E.beginAt j < t ∨ F.beginAt j < t →
    E.beginAt j = F.beginAt j ∧ E.start j = F.start j ∧ E.role j = F.role j
  left : I → R
  right : I → R
  earlier : I → C
  later : I → C
  test : R → C → Prop
  avoid : R → C → Prop
  predictLeft : ∀ i j, E.predicts i j ↔ test (left i) (earlier j)
  predictRight : ∀ i j, F.predicts i j ↔ test (right i) (later j)
  checkLeft : ∀ i j, E.past j i ↔ avoid (left i) (earlier j)
  checkRight : ∀ i j, F.past j i ↔ avoid (right i) (later j)
  reading : ∀ i, E.beginAt i < t → E.loaded t lag i →
    E.finish i = F.finish i ∧ E.last i = F.last i ∧ left i = right i ∧
    (E.role i = .slot → (E.weak i ↔ F.weak i))
  visible : ∀ j, E.beginAt j < t → E.visible t j → earlier j = later j

theorem Readings.disclosures (h : Readings E F R C t lag) : E.Disclosed F t lag := by
  refine ⟨h.positive,h.near,h.time,h.opened,?_,?_⟩
  · intro i p known
    obtain ⟨u,v,_,w⟩ := h.reading i p known
    exact ⟨u,v,w⟩
  · intro i j p known _ prior seen
    obtain ⟨_,_,rw',_⟩ := h.reading i p known
    rw [h.predictLeft,h.predictRight,h.checkLeft,h.checkRight,rw',h.visible _ prior seen]
    exact ⟨Iff.rfl,Iff.rfl⟩

end GSH.Control.Episode
namespace GSH.Pay
open GSH.Control
variable {I α S : Type}

namespace Board
variable (D : Board I α S)

/-- The local question is whether an application could pay here on
the present episode. It must also occur on the ordinary prefix.
No use of q's future or the actual first winner occurs in the test. -/
def focus (t : Nat) : Board I α S := {D with valid := fun i => D.valid i ∧ D.E.hits i=t}
def active (i : I) (t : Nat) := i ∈ D.keys ∧ D.valid i ∧ D.E.hits i = t

theorem member {L : Limits} {A : Tape α} {i : I} {r : Answer α S}
    (actual : first L A D.queue = some (i,r)) : i ∈ D.keys := by
  unfold queue at actual
  generalize D.keys = xs at *
  induction xs with
  | nil => contradiction
  | cons j tail ih =>
    rw [pending] at actual
    split at actual
    · rw [first] at actual
      cases ok : (D.action j).run L A with
      | none =>
        rw [ok] at actual
        exact List.mem_cons_of_mem _ (ih actual)
      | some x =>
        rw [ok] at actual
        cases actual
        exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih actual)

/-- Characterization on one ordinary site. Unlike Board.paid this
statement also covers an earlier non-geometric candidate whose
tests would pass merely on table signs. -/
theorem local_iff {L : Limits} {A : Tape α} {i : I} {r : Answer α S} {t : Nat} :
    first L A (D.focus t).queue = some (i,r) ↔
    D.active i t ∧ D.E.Wins i ∧ (D.action i).run L A = some r := by
  constructor
  · intro ok
    obtain ⟨won,valid,effect⟩ := (D.focus t).won ok
    exact ⟨⟨(D.focus t).member ok,valid⟩,won,effect⟩
  · rintro ⟨⟨listed,valid,time⟩,wins,paid⟩
    unfold queue
    change first L A ((D.focus t).pending D.keys) = _
    generalize D.keys = xs at listed ⊢
    induction xs with
    | nil => contradiction
    | cons j tail ih =>
      rw [pending]
      split
      · rename_i appear
        have early : D.E.hits j = t := appear.2.2
        have eq := D.E.unique (i:=j) appear.1 wins (early.trans time.symm)
        subst j
        change first L A ((i,D.action i)::_) = _
        simp [first,paid]
      · rename_i missing
        have ne : i ≠ j := by
          intro h
          subst j; exact missing ⟨wins,valid,time⟩
        exact ih ((List.mem_cons.mp listed).resolve_left ne)

theorem actual_site {L : Limits} {A : Tape α} {i : I} {r : Answer α S}
    (winner : first L A D.queue = some (i,r)) :
    first L A (D.focus (D.E.hits i)).queue = some (i,r) := by
  obtain ⟨win,valid,pay⟩ := D.won winner
  exact D.local_iff.mpr ⟨⟨D.member winner,valid,rfl⟩,win,pay⟩

/-- Nothing whose event is strictly earlier could locally pay.
The whole list is sorted by the actual event order. -/
theorem no_earlier {L : Limits} {A : Tape α} {i : I} {r : Answer α S}
    (winner : first L A D.queue = some (i,r)) {t : Nat} (past : t < D.E.hits i) :
    first L A (D.focus t).queue = none := by
  cases ready : first L A (D.focus t).queue with
  | none => rfl
  | some p =>
    obtain ⟨j,x⟩ := p
    obtain ⟨⟨member,valid,time⟩,wins,pay⟩ := D.local_iff.mp ready
    have ordered := D.order
    unfold queue at winner
    generalize D.keys = xs at member ordered winner
    induction xs with
    | nil => contradiction
    | cons k tail ih =>
      obtain ⟨before,sorted⟩ := List.pairwise_cons.mp ordered
      by_cases eq : k=j
      · subst k
        rw [pending,ite_eq_left ⟨wins,valid⟩,first,pay] at winner
        cases winner; omega
      have still := (List.mem_cons.mp member).resolve_left (Ne.symm eq)
      rw [pending] at winner
      split at winner
      · rw [first] at winner
        cases eligible : (D.action k).run L A with
        | none =>
          rw [eligible] at winner
          exact ih still sorted winner
        | some v =>
          rw [eligible] at winner
          cases winner
          have := before j still
          omega
      · exact ih still sorted winner

theorem absent {L : Limits} {A : Tape α} (noneLeft : first L A D.queue = none) (t : Nat) :
    first L A (D.focus t).queue = none := by
  cases ready : first L A (D.focus t).queue with
  | none => rfl
  | some p =>
    obtain ⟨j,x⟩ := p
    obtain ⟨⟨member,valid,_⟩,wins,pay⟩ := D.local_iff.mp ready
    unfold queue at noneLeft
    generalize D.keys = xs at member noneLeft
    induction xs with
    | nil => contradiction
    | cons k tail ih =>
      by_cases eq : k=j
      · subst k
        rw [pending,ite_eq_left ⟨wins,valid⟩,first,pay] at noneLeft
        contradiction
      have still := (List.mem_cons.mp member).resolve_left (Ne.symm eq)
      rw [pending] at noneLeft
      split at noneLeft
      · rw [first] at noneLeft
        cases eligible : (D.action k).run L A with
        | none =>
          rw [eligible] at noneLeft
          exact ih still noneLeft
        | some v =>
          rw [eligible] at noneLeft
          contradiction
      · exact ih still noneLeft

end Board

namespace Offer
variable {e f : Offer α S} {L : Limits} {A B : Tape α}

/-- The active fields include the checked issue and map, the earlier
geometry, packet entries since the issue and the real elapsed count.
An offer can be tested at a prefix while the success of the proposed
child is still unknown. -/
structure Same (L : Limits) (A B : Tape α) (e f : Offer α S) : Prop where
  cache : Tape.Shared L.d A B
  cmd : e.command = f.command
  length : e.span = f.span
  earlier : ∀ i, i < e.span → e.newer i = f.newer i

theorem Same.run (h : Same L A B e f) : e.run L A = f.run L B := by
  have size : e.command.mode.width L ≤ L.d := by
    have := L.window
    cases e.command.mode <;> simp only [Mode.width] <;> omega
  have incoming : e.incoming L A = f.incoming L B := by
    funext a
    unfold incoming Tape.cut Tape.advance
    rw [←h.cmd,←h.length]
    split
    · split
      · apply h.earlier; assumption
      · apply h.cache; omega
    · rfl
  unfold Offer.run
  rw [h.cmd,incoming,h.length]
end Offer

/-- Comparison of the data visible by arrival at t. No test is
placed on the future occurrence or identity of the first winner. -/
structure SharedSite (L : Limits) (D F : Board I α S) (A B : Tape α) (t lag : Nat) : Prop where
  knows : D.E.Disclosed F.E t lag
  rank : ∀ i, D.active i t ↔ F.active i t
  timing : ∀ i, D.active i t → D.E.Opening i t lag ∧ F.E.Opening i t lag
  general : ∀ i, D.active i t → D.E.general i = F.E.general i
  material : ∀ i, D.active i t → Offer.Same L A B (D.action i) (F.action i)

namespace SharedSite
variable {L : Limits} {D F : Board I α S} {A B : Tape α} {t lag : Nat}

theorem decision (s : SharedSite L D F A B t lag) :
    first L A (D.focus t).queue = first L B (F.focus t).queue := by
  have both : ∀ i x, first L A (D.focus t).queue = some (i,x) ↔
      first L B (F.focus t).queue = some (i,x) := by
    intro i x
    rw [D.local_iff,F.local_iff]
    by_cases active : D.active i t
    · obtain ⟨p,q⟩ := s.timing i active
      rw [s.rank,s.knows.determined p q (s.general i active),(s.material i active).run]
    · have absent : ¬F.active i t := fun y => active ((s.rank i).mpr y)
      simp [active,absent]
  cases e : first L A (D.focus t).queue with
  | some p => exact ((both p.1 p.2).mp e).symm
  | none =>
    cases f : first L B (F.focus t).queue with
    | none => rfl
    | some p =>
      have := (both p.1 p.2).mpr f
      rw [e] at this; contradiction
end SharedSite

end GSH.Pay
