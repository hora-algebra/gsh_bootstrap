module

public import GSH.Mixed.Correction
public import GSH.Mixed.Recall

@[expose] public section

/-!
Comparing continuations on one actual suffix, §§24–26.
No equality of values on other words is part of a checkpoint.
The exponent of a carried offer is the remaining product.
-/
set_option autoImplicit false
namespace GSH.Mixed.Engine
open GSH.Pay GSH.Control GSH.Avoider
open scoped Classical
noncomputable section

variable {α I K S M V : Type} {T : Action α M V} {E : Engine I K S M V}
  {P Q R : Mark K S V} {p : M} {i j : I} {a : Answer K S}
  {t w : Nat} {keep : I → Prop}

structure Ordinary (E : Engine I K S M V) (T : Action α M V) (P Q : Mark K S V)
    (p : M) (keep : I → Prop) : Prop where
  entry : Q.value=T.act P.value p
  board : (E.book P).Projected (E.book Q) E.limits P.tape Q.tape keep
  idle : (E.fallback P.state).after=(E.fallback Q.state).after
  trim : Effect.Trim T p (E.fallback P.state).effect (E.fallback Q.state).effect
  paid : ∀ i, (E.book Q).Usable i → Effect.Trim T p (E.paid P.state i) (E.paid Q.state i)

theorem Ordinary.equal (h : E.Ordinary T P Q p keep) (ok : E.Valid T) :
    E.answer T P=E.answer T Q := by
  have same : E.pick P.toCursor=E.pick Q.toCursor := h.board.equal
  cases payment : E.pick Q.toCursor with
  | none =>
    apply ok.same_turn
    · rw [E.noPay (same.trans payment),E.noPay payment,h.idle]
    · rw [E.noPay (same.trans payment),E.noPay payment,h.entry]
      exact h.trim.equal _
  | some pair =>
    obtain ⟨i,a⟩ := pair
    have price := h.paid i ((E.book Q).ready payment).usable
    apply ok.same_turn
    · rw [E.wins (same.trans payment),E.wins payment]
      rfl
    · rw [E.wins (same.trans payment),E.wins payment,h.entry]
      exact price.equal _

structure Free (E : Engine I K S M V) (T : Action α M V) (P Q : Mark K S V)
    (p : M) (keep : I → Prop) (t : Nat) : Prop where
  entry : Q.value=T.act P.value p
  fresh : (E.book P).Free (E.book Q) E.limits P.tape Q.tape keep t
  idle : (E.fallback P.state).after=(E.fallback Q.state).after
  trim : Effect.Trim T p (E.fallback P.state).effect (E.fallback Q.state).effect
  paid : ∀ i, (E.book Q).Usable i → Effect.Trim T p (E.paid P.state i) (E.paid Q.state i)

theorem Free.transfer (h : E.Free T P Q p keep t) :
    E.Ordinary T P Q p keep := ⟨h.entry,h.fresh.toProjected,h.idle,h.trim,h.paid⟩

theorem Free.equal (h : E.Free T P Q p keep t) (ok : E.Valid T) :
    E.answer T P=E.answer T Q := h.transfer.equal ok

structure Carried (E : Engine I K S M V) (T : Action α M V)
    (P Q : Mark K S V) (p : M) (i j : I) (a : Answer K S) (t w : Nat) : Prop where
  entry : Q.value=T.act P.value p
  old : (E.book P).Witness E.limits P.tape i a
  recalled : (E.book P).Recall (E.book Q) E.limits P.tape Q.tape i j t w
  remnant : Effect.Trim T p (E.paid P.state i) (E.paid Q.state j)

theorem Carried.equal (h : E.Carried T P Q p i j a t w) (ok : E.Valid T) :
    E.answer T P=E.answer T Q := by
  have firstP : E.pick P.toCursor=some (i,a) := h.old.actual
  have firstQ : E.pick Q.toCursor=some (j,a) := h.recalled.pay h.old.here
  apply ok.same_turn
  · rw [E.wins firstP,E.wins firstQ]
    rfl
  · rw [E.wins firstP,E.wins firstQ,h.entry]
    exact h.remnant.equal _

inductive Checkpoint (E : Engine I K S M V) (T : Action α M V)
    (P Q : Mark K S V) : Prop
  | identical (same : P=Q)
  | clear {p : M} {keep : I → Prop} {t : Nat} (fresh : E.Free T P Q p keep t)
  | install {p : M} {i j : I} {a : Answer K S} {t w : Nat} (carry : E.Carried T P Q p i j a t w)

theorem Checkpoint.equal (h : E.Checkpoint T P Q) (ok : E.Valid T) :
    E.answer T P=E.answer T Q := by
  cases h with
  | identical same => rw [same]
  | clear fresh => exact fresh.equal ok
  | install carry => exact carry.equal ok

end
end GSH.Mixed.Engine
