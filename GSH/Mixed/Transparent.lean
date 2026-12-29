module

public import GSH.Mixed.Checkpoint

@[expose] public section

/-!
A genuine state transmission at a completed port may leave
old candidates pending. An ordinary free checkpoint may discard
them. Both yield an instance of the same comparison, with the
cache issue handled for every retained application.
-/
set_option autoImplicit false
namespace GSH.Mixed.Engine
open GSH.Pay GSH.Control GSH.Avoider
open scoped Classical
noncomputable section
variable {α I K S M V : Type} {T : Action α M V} {E : Engine I K S M V}
  {P Q R : Mark K S V} {p : M} {i j : I} {a : Answer K S}
  {t w : Nat} {keep : I → Prop}

/-- Every application which was not already decided at the
ordered cut can retain its packet and its installation obligations.
Here elapsed times are allowed to be zero, and the suffix histories
need not come from common letters. -/
structure Transparent (E : Engine I K S M V) (T : Action α M V)
    (P Q : Mark K S V) (p : M) (t : Nat) : Prop where
  entry : Q.value=T.act P.value p
  prior : (E.book P).Quiet E.limits P.tape t
  cells : ∀ i, (E.book Q).Usable i ↔ t < (E.book P).E.hits i ∧ (E.book P).Usable i
  order : ∀ i j, (E.book Q).Usable i → (E.book Q).Usable j →
    (E.book Q).E.hits i<(E.book Q).E.hits j → (E.book P).E.hits i<(E.book P).E.hits j
  reads : ∀ i, (E.book Q).Usable i →
    ((E.book P).action i).run E.limits P.tape=((E.book Q).action i).run E.limits Q.tape
  idle : (E.fallback P.state).after=(E.fallback Q.state).after
  trim : Effect.Trim T p (E.fallback P.state).effect (E.fallback Q.state).effect
  paid : ∀ i, (E.book Q).Usable i → Effect.Trim T p (E.paid P.state i) (E.paid Q.state i)

theorem Transparent.transfer (h : E.Transparent T P Q p t) :
    E.Ordinary T P Q p (fun i => t < (E.book P).E.hits i) :=
  ⟨h.entry,
   ⟨fun _ _ no w => False.elim (no (h.prior.before w)),h.cells,h.order,h.reads⟩,
   h.idle,h.trim,h.paid⟩

theorem Transparent.equal (h : E.Transparent T P Q p t) (ok : E.Valid T) :
    E.answer T P=E.answer T Q := h.transfer.equal ok
end
end GSH.Mixed.Engine
