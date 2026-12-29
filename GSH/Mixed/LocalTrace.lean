module

public import GSH.Mixed.Transparent
public import GSH.Mixed.Script

@[expose] public section

/-!
A bounded interrogation up to a position can include multiple
payments and seals. A seal consults all local questions of its
segment. A successful payment consults no site after itself.
-/
set_option autoImplicit false
namespace GSH.Mixed.Engine
open GSH.Pay GSH.Control GSH.Avoider
open scoped Classical
noncomputable section

variable {α I K S M V : Type} {T : Action α M V} {E : Engine I K S M V}
  {P Q R : Mark K S V}

theorem noEarlier (E : Engine I K S M V) {P : Mark K S V}
    (throughEnd : (E.book P).Quiet E.limits P.tape (E.book P).E.stop) :
    E.pick P.toCursor=none := by
  cases hit : E.pick P.toCursor with
  | none => rfl
  | some pair =>
    obtain ⟨i,a⟩ := pair
    have usable := (E.book P).ready hit
    have := throughEnd.before usable
    have := usable.tests.inSegment
    omega

inductive LocalStep (E : Engine I K S M V) (T : Action α M V)
    (P Q : Mark K S V) : Prop
  | paid {i a}
      (marks : (E.book P).Witness E.limits P.tape i a)
      (next : E.resume a=Q.toCursor)
      (observer : (E.paid P.state i).read T P.value=Q.value)
  | closing
      (quiet : (E.book P).Quiet E.limits P.tape (E.book P).E.stop)
      (next : (E.fallback P.state).after=some Q.toCursor)
      (observer : (E.fallback P.state).effect.read T P.value=Q.value)

theorem LocalStep.actual (h : E.LocalStep T P Q) : E.edge T P Q := by
  cases h with
  | paid marks next observer => exact award_edge marks.actual next observer
  | closing quiet next observer => exact idle_edge (E.noEarlier quiet) next observer

theorem edge.localStep (h : E.edge T P Q) : E.LocalStep T P Q := by
  obtain ⟨next,observer⟩ := h
  cases hit : E.pick P.toCursor with
  | none =>
    rw [E.noPay hit] at next observer
    exact .closing (fun n _ => (E.book P).absent hit n) next observer.symm
  | some pair =>
    obtain ⟨i,a⟩ := pair
    rw [E.wins hit] at next observer
    exact .paid (Board.witness hit) (Option.some.inj next) observer.symm

inductive LocalTrace (E : Engine I K S M V) (T : Action α M V) :
    Mark K S V → Mark K S V → Prop
  | nil (P : Mark K S V) : LocalTrace E T P P
  | step {P Q R : Mark K S V} : E.LocalStep T P Q → LocalTrace E T Q R → LocalTrace E T P R

theorem LocalTrace.path (h : E.LocalTrace T P Q) : E.Path T P Q := by
  induction h with
  | nil => exact .base _
  | step h _ ih => exact .more h.actual ih

theorem Path.trace (h : E.Path T P Q) : E.LocalTrace T P Q := by
  induction h with
  | base => exact .nil _
  | more h _ ih => exact .step h.localStep ih

theorem LocalTrace.equal (h : E.LocalTrace T P Q) (ok : E.Valid T) :
    E.answer T P=E.answer T Q := ok.through h.path
end
end GSH.Mixed.Engine
