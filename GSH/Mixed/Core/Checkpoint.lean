module

public import GSH.Mixed.Core.PaymentTrace
public import GSH.Mixed.Core.Opportunity

@[expose] public section

/-!
Bridge the two uses of a checkpoint. A genuine free instant of
the selected trace implies survival of its first winner under
deletion and the change of time origin. All newly eligible offers
are compared at the reduced count, not at the original number.
-/
set_option autoImplicit false
namespace GSH.Pay
open GSH.Recall
variable {I α S : Type} {L : Limits}

def projectedAfter (t : Nat) (keep : I → Bool) (xs : List (I × Offer α S)) :=
  (projected keep xs).map (fun p => (p.1,p.2.shorten t))

theorem first_project {A B : Tape α} {keep : I → Bool} {xs : List (I × Offer α S)}
    {t : Nat}
    (gone : ∀ i u, first L A xs=some (i,u) → keep i)
    (left : ∀ i e, (i,e)∈xs → keep i →
      t ≤ e.span ∧ (t < e.span ∨ e.command.mode = .terminalV) ∧ (e.shorten t).Fresh L) :
    first L A xs=first L B (projectedAfter t keep xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,e⟩ := p
    have tail : ∀ i f, (i,f)∈xs → keep i →
        t ≤ f.span ∧ (t < f.span ∨ f.command.mode = .terminalV) ∧ (f.shorten t).Fresh L :=
      fun i f mem => left i f (List.mem_cons_of_mem _ mem)
    cases h : e.run L A with
    | some v =>
      have stay := gone i v (by simp [first,h])
      obtain ⟨age,later,ok⟩ := left i e (by simp) stay
      have outcome := Offer.independent age later ok A B
      simp [first,projectedAfter,projected,h,stay,←outcome]
    | none =>
      have rest := ih (fun j v hit => gone j v (by simp [first,h,hit])) tail
      cases kept : keep i with
      | false => simpa [first,projectedAfter,projected,h,kept] using rest
      | true =>
        obtain ⟨age,later,ok⟩ := left i e (by simp) kept
        have outcome := Offer.independent age later ok A B
        simpa [first,projectedAfter,projected,h,kept,←outcome] using rest

namespace Reporting
variable {C : Program I α S} {T q n : Nat} {H : Reporting C T}
  {A B : Tape α} {x y : S}

/-- q is a logical visit index on this trace. Beginning a new
application in that block is permitted, installing an unpaid older
owner in that block is irrelevant to this projection. -/
def retains (H : Reporting C T) (x : S) (q : Nat) (i : I) : Bool :=
  !(H.note x i).installed && decide (2*q ≤ (H.note x i).born)

structure Counted (H : Reporting C T) (L : Limits) (x : S) : Prop where
  endpoint : ∀ i e, (i,e)∈C.queue x → (H.note x i).hit =
    H.time x+e.span+(if e.command.mode=.terminalV then 1 else 0)
  high : ∀ i e a, (i,e)∈C.queue x → (H.note x i).installed=false →
    e.command.mode=.orbitH a → L.H ≤ 2*((H.note x i).hit-(H.note x i).born/2)
  low : ∀ i e b, (i,e)∈C.queue x → (H.note x i).installed=false →
    e.command.mode=.orbitV b → b ≤ (H.note x i).hit-(H.note x i).born/2

theorem Counted.elapsed (data : H.Counted L x) (time : H.time x ≤ q)
    {i : I} {e : Offer α S} (mem : (i,e)∈C.queue x) (keep : H.retains x q i) :
    q-H.time x ≤ e.span ∧
    (q-H.time x < e.span ∨ e.command.mode=.terminalV) ∧
    (e.shorten (q-H.time x)).Fresh L := by
  have paid := data.endpoint i e mem
  have order := (H.age _ _ _ mem).later
  simp only [retains,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at keep
  have soon : q-H.time x ≤ e.span ∧
      (q-H.time x < e.span ∨ e.command.mode=.terminalV) := by
    by_cases t : e.command.mode=.terminalV
    · rw [ite_eq_left t] at paid
      exact ⟨by omega,Or.inr t⟩
    · rw [ite_eq_right t] at paid
      exact ⟨by omega,Or.inl (by omega)⟩
  refine ⟨soon.1,soon.2,?_⟩
  unfold Offer.Fresh Offer.shorten
  cases kind : e.command.mode with
  | orbitH a =>
    have := data.high i e a mem keep.1 kind
    simp only [kind,reduceCtorEq,ite_false] at paid
    simp only
    omega
  | orbitV b =>
    have := data.low i e b mem keep.1 kind
    simp only [kind,reduceCtorEq,ite_false] at paid
    simp only
    omega
  | generalH | generalV | terminalV => trivial

def Free (H : Reporting C T) (L : Limits) (n : Nat) (x : S) (A : Tape α) (q : Nat) : Prop :=
  ¬ ∃ a∈H.log L n x A, a.held q

theorem notDropped (time : H.time x ≤ q)
    (free : H.Free L (n+1) x A q)
    (inside : ∀ a∈H.log L (n+1) x A, q<a.hit)
    (i : I) (u : Answer α S) (firstOne : first L A (C.queue x)=some (i,u)) :
    H.retains x q i := by
  have present := H.appears (n:=n) L firstOne
  have before := inside _ present
  have none : ¬ (H.note x i).held q := fun hold => free ⟨_,present,hold⟩
  have born : 2*q ≤ (H.note x i).born :=
    Nat.le_of_not_lt (fun lo => none ⟨before,Or.inl lo⟩)
  obtain ⟨e,mem,_⟩ := chosen firstOne
  have fresh : (H.note x i).installed=false := by
    cases eq : (H.note x i).installed with
    | false => rfl
    | true =>
      have := (H.earlier _ _ _ mem eq).1
      exact False.elim (none ⟨before,Or.inr ⟨by omega,eq⟩⟩)
  simp [retains,born,fresh]

/-- The semantic calculation in the restored state may have no
cache in common with the old episode beginning. Its projected
queue uses factual histories and the same non-cache actions. -/
theorem resume (data : H.Counted L x) (time : H.time x ≤ q)
    (free : H.Free L (n+1) x A q)
    (inside : ∀ a∈H.log L (n+1) x A, q<a.hit)
    (next : C.queue y=projectedAfter (q-H.time x) (H.retains x q) (C.queue x))
    (close : C.exhausted x=C.exhausted y) :
    C.run L (n+1) x A=C.run L (n+1) y B := by
  have same := first_project (B:=B) (t:=q-H.time x) (H.notDropped time free inside)
    (fun _ _ => data.elapsed time)
  rw [Program.run,Program.run,next,close,same]

end Reporting
end GSH.Pay
