module

public import GSH.Mixed.Correction

@[expose] public section

/-!
The four cases of §23.5, covering also the single-incidence
specializations. A discharged U has no stored observer to subtract
again. The terminal close is allowed to install its fixed next
control, including an outgoing discharged U script.
-/
set_option autoImplicit false
namespace GSH.Pay.Board
open GSH.Control
open scoped Classical
noncomputable section
variable {I K S : Type} {D : Board I K S} {i : I}
  {L : Limits} {A : Tape K} {t : Nat}

theorem quiet_start (early : ∀ j, j ∈ D.keys → D.valid j → t ≤ D.E.finish j) :
    D.Quiet L A t := by
  intro n le
  cases paid : first L A (D.focus n).queue with
  | none => rfl
  | some pair =>
    obtain ⟨j,a⟩ := pair
    obtain ⟨⟨m,v,e⟩,tests,_⟩ := D.local_iff.mp paid
    have := tests.active
    have := early _ m v
    omega
end
end GSH.Pay.Board

namespace GSH.Mixed.Engine
open GSH.Pay GSH.Control GSH.Avoider
open scoped Classical
noncomputable section
variable {α I K S M V X : Type} {T : Action α M V} {E : Engine I K S M V}
  {P Q R : Mark K S V} {x y : V} {i j : I} {a : Answer K S}
  {o : Exit K S M V} {u v : M} {e : Effect M V}

inductive AfterDischarge (E : Engine I K S M V) (X : Type)
    (P Q : Mark K S V) : Prop
  | launch {p : (E.book P).Profile X} {i : I} {a : Answer K S}
      (candidate : p.Launch E.limits P.tape i a)
      (initial : ∀ j, j ∈ (E.book P).keys → (E.book P).valid j →
        (E.book P).E.beginAt i ≤ (E.book P).E.finish j)
      (price : (E.paid P.state i).add=Q.value)
      (next : E.resume a=Q.toCursor)
  | closing
      (high : ∀ i, i ∈ (E.book P).keys → (E.book P).valid i →
        (E.book P).E.role i=.visit)
      (short : ∀ i, i ∈ (E.book P).keys → (E.book P).valid i →
        (E.book P).E.block (E.book P).E.stop <
          (E.book P).E.start i + (E.book P).E.H)
      (price : (E.fallback P.state).effect.add=Q.value)
      (next : (E.fallback P.state).after=some Q.toCursor)

theorem AfterDischarge.edge (h : E.AfterDischarge X P Q)
    (onto : Onto T) (zero : P.value=T.zero) : E.edge T P Q := by
  cases h with
  | launch candidate initial price next =>
    apply award_edge (candidate.forces (Board.quiet_start initial)) next
    rw [zero]
    exact Effect.discharged onto price
  | closing high short price next =>
    apply idle_edge (Board.short_span high short) next
    rw [zero]
    exact Effect.discharged onto price

/-- Local instructions on a physical pairing. P denotes the
current episode origin **after** all earlier actual payments,
but before the physical reading. Q is the promised high or low
target, which may itself admit a separate continuation proof. -/
inductive Instruction (E : Engine I K S M V) (X : Type) (T : Action α M V)
    (P Q : Mark K S V) : Prop
  | fresh {p : (E.book P).Profile X} {i : I} {a : Answer K S} {u : M} {x : V}
      (read : E.AtClaim T P p i u x)
      (launch : p.Launch E.limits P.tape i a)
      (price : Effect.Nominal T (E.paid P.state i) u x Q.value)
      (next : E.resume a=Q.toCursor)
  | hard {p : (E.book P).Profile X} {i : I} {u : M} {x : V}
      (read : E.AtClaim T P p i u x)
      (closing : p.Hard i)
      (price : Effect.Nominal T (E.fallback P.state).effect u x Q.value)
      (next : (E.fallback P.state).after=some Q.toCursor)
  | script {p : (E.book P).Profile X} {i : I} {u : M} {x : V} {R : Mark K S V}
      (read : E.AtClaim T P p i u x)
      (closing : p.Hard i)
      (price : Effect.Nominal T (E.fallback P.state).effect u x T.zero)
      (next : (E.fallback P.state).after=some R.toCursor)
      (discharged : R.value=T.zero)
      (script : E.AfterDischarge X R Q)

theorem Instruction.path (h : E.Instruction X T P Q) (onto : Onto T) :
    E.Path T P Q := by
  cases h with
  | fresh read launch price next => exact (read.soft launch price next).path
  | hard read closing price next => exact (read.hard closing price next).path
  | script read closing price next discharged script =>
    rw [←discharged] at price
    exact .more (read.hard closing price next) (script.edge onto discharged).path
end
end GSH.Mixed.Engine
