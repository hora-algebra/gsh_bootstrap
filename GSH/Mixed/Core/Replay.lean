module

public import GSH.Mixed.Core.Receipt

@[expose] public section

/-!
Checkpoint deletion and resumption through arbitrary finite
continuations. On a fixed word each ordinary episode can be presented
as a list of offered events sorted by payment, including *all*
competitors through the end on its uninterrupted orbit. This file
does not assume deletion of earlier applications preserves the
outcome at the first payment. It proves that assertion.

An event is included only if its non-cache tests pass. Those depend
on public controls (all unconditional forecasts and the nominal
geometry), not on whether an earlier application has been dropped.
Retention of exactly these controls and therefore of the projected
list is the input about the non-cache side in this file.
-/
set_option autoImplicit false
namespace GSH.Pay

variable {I α S : Type}

def first (L : Limits) (A : Tape α) :
    List (I × Offer α S) → Option (I × Answer α S)
  | [] => none
  | (i,e) :: rest =>
    match e.run L A with
    | some x => some (i,x)
    | none => first L A rest

def projected (keep : I → Bool) (xs : List (I × Offer α S)) :=
  xs.filter fun b => keep b.1

/-- A retained event is a fresh launch at or after the checkpoint.
A terminal or general needs no old cache. For a fresh V at a pair
the launch is at its U (so a dismissed U cannot create a new V).
The post of a fresh V cannot precede this launch. -/
def Offer.Fresh (L : Limits) (e : Offer α S) : Prop :=
  match e.command.mode with
  | .orbitH _ => L.H ≤ 2*e.span
  | .orbitV b => b ≤ e.span
  | _ => True

/-- A retained V already active at this checkpoint has original post
age j here and age j+span at its payment, without any reset. -/
def Offer.CarriedV (e : Offer α S) (j : Nat) : Prop :=
  match e.command.mode with
  | .orbitV b => b = j+e.span
  | .generalV | .terminalV => True
  | _ => False

theorem Offer.Fresh.safe {e : Offer α S} {L : Limits} {w : Nat}
    (h : e.Fresh L) (positive : 0 < w) : e.safe L w := by
  have scale := L.veryLong
  unfold Offer.Fresh at h
  unfold Offer.safe
  cases b : e.command.mode <;> simp only [b, Mode.width] at * <;> omega

theorem Offer.CarriedV.safe {e : Offer α S} {L : Limits} {j : Nat}
    (h : e.CarriedV j) : e.safe L (j+1) := by
  unfold Offer.CarriedV at h
  unfold Offer.safe
  cases b : e.command.mode <;> simp only [b, Mode.width] at * <;> omega

/-- Unpaid carried applications can be omitted, even ones that would
pay at a later time if the actual first winner were removed. -/
theorem first_after {A B : Tape α} {L : Limits} {w : Nat}
    {keep : I → Bool} {xs : List (I × Offer α S)}
    (ok : Tape.Shared w A B)
    (safe : ∀ i e, (i,e) ∈ xs → keep i → e.safe L w)
    (survives : ∀ i x, first L A xs = some (i,x) → keep i) :
    first L A xs = first L B (projected keep xs) := by
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨i,e⟩ := p
    have remain : ∀ j f, (j,f) ∈ tail → keep j → f.safe L w :=
      fun j f h => safe j f (List.mem_cons_of_mem _ h)
    cases on : e.run L A with
    | some x =>
      have kept := survives i x (by simp [first,on])
      have eq := Offer.agrees ok (safe i e (by simp) kept)
      simp [first,projected,on,kept,←eq]
    | none =>
      have next := ih remain (fun j y e' => survives j y (by simp [first,on,e']))
      cases kept : keep i with
      | false => simpa [first,projected,on,kept] using next
      | true =>
        have eq := Offer.agrees ok (safe i e (by simp) kept)
        simpa [first,projected,on,kept,←eq] using next

structure Program (I α S : Type) where
  queue : S → List (I × Offer α S)
  exhausted : S → S

structure Trace (I S : Type) where
  events : List I
  output : S

def advanceTrace (done : S) (cont : S → Tape α → Trace I S) :
    Option (I × Answer α S) → Trace I S
  | none => ⟨[],done⟩
  | some (i,.stop x) => ⟨[i],x⟩
  | some (i,.next q A) =>
    let suffix := cont q A
    ⟨i :: suffix.events,suffix.output⟩

namespace Program
variable (C : Program I α S) (L : Limits)

/-- Fuel permits any finite number of later payments. At a zero
budget only the post-payment state is recorded. The comparisons are
stated for every positive budget, with no common bound imposed. -/
def run : Nat → S → Tape α → Trace I S
  | 0, q, _ => ⟨[],q⟩
  | n+1, q, A => advanceTrace (C.exhausted q) (run n)
      (first L A (C.queue q))

theorem replay {x y : S} {A B : Tape α} {keep : I → Bool} {w : Nat}
    (admit : C.queue y = projected keep (C.queue x))
    (closure : C.exhausted x = C.exhausted y)
    (ok : Tape.Shared w A B)
    (safe : ∀ i e, (i,e) ∈ C.queue x → keep i → e.safe L w)
    (survives : ∀ i z, first L A (C.queue x) = some (i,z) → keep i)
    (n : Nat) : C.run L (n+1) x A = C.run L (n+1) y B := by
  have eq := first_after ok safe survives
  rw [run,run,closure,admit,eq]

/-- Free checkpoint (§24.1). Nothing requires all older applications
to be individually incapable of success. They need only be distinct
from the actual first winner. The actual entry at q itself is kept. -/
theorem free {x y : S} {A B : Tape α} {keep : I → Bool}
    (admit : C.queue y = projected keep (C.queue x))
    (closure : C.exhausted x = C.exhausted y)
    (same : A 0 = B 0)
    (birth : ∀ i e, (i,e) ∈ C.queue x → keep i → e.Fresh L)
    (noWinner : ∀ i z, first L A (C.queue x) = some (i,z) → keep i)
    (n : Nat) : C.run L (n+1) x A = C.run L (n+1) y B := by
  have eq : Tape.Shared 1 A B := fun a h => by rw [show a=0 by omega]; exact same
  exact C.replay L admit closure eq
    (fun i e p h => (birth i e p h).safe (by omega)) noWinner n

/-- Retaining an installed V while discarding every earlier entry
strictly preceding its own post (§24.1). This version also works if
it happens not to pay and a fresh launch wins instead. -/
theorem recalled {x y : S} {A B : Tape α} {keep : I → Bool} {j : Nat}
    (admit : C.queue y = projected keep (C.queue x))
    (closure : C.exhausted x = C.exhausted y)
    (common : Tape.Shared (j+1) A B)
    (birth : ∀ i e, (i,e) ∈ C.queue x → keep i → e.Fresh L ∨ e.CarriedV j)
    (survives : ∀ i z, first L A (C.queue x) = some (i,z) → keep i)
    (n : Nat) : C.run L (n+1) x A = C.run L (n+1) y B := by
  apply C.replay L admit closure common _ survives n
  intro i e p h
  rcases birth i e p h with f|v
  · exact f.safe (by omega)
  · exact v.safe

/-- A transfer may give the first winner a different name. State,
older restrictions, subsequent events and the final output are
unaffected if the two issuing effects agree. -/
theorem after_crossing {i j : I} {x y : S} {A B : Tape α} {r : Answer α S}
    (orig : first L A (C.queue x) = some (i,r))
    (transfer : first L B (C.queue y) = some (j,r)) (n : Nat) :
    (C.run L (n+1) x A).events.tail = (C.run L (n+1) y B).events.tail ∧
    (C.run L (n+1) x A).output = (C.run L (n+1) y B).output := by
  cases r <;> simp [run,orig,transfer,advanceTrace]

end Program
end GSH.Pay
