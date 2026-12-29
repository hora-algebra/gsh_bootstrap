module

public import GSH.Mixed.Registry

@[expose] public section

/-!
Numerical semantics on arbitrary entries.
-/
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


variable (S J E)
def invoice (t : Incidence.Program α M V D₀ b Aux g.d) :
    Option (Nat × Bid p M V) :=
  if h : ∃ a : Nat × Bid p M V, ∃ i, S.Due J E t i a.1 a.2 then some h.choose else none

variable {S J E}
theorem invoice_ok (e : S.invoice J E t=some (j,d₀)) :
    ∃ i, S.Due J E t i j d₀ := by
  unfold invoice at e
  split at e
  · next h =>
    have k := h.choose_spec
    rw [Option.some.inj e] at k
    exact k
  contradiction

theorem Due.invoice (h : S.Due J E t i j d₀) :
    S.invoice J E t=some (j,d₀) := by
  unfold Dossier.invoice
  split
  · next k =>
    obtain ⟨_,g⟩ := k.choose_spec
    obtain ⟨_,a,b⟩ := g.unique h
    exact congrArg some (Prod.ext a b)
  next k => exact False.elim (k ⟨(j,d₀),i,h⟩)

theorem uncovered (e : S.invoice J E t=none) : S.Quiet J E t (t.length+1) := by
  suffices h : ∀ q, S.Quiet J E t q from h _
  intro q
  induction q with
  | zero => exact Quiet.initial.down (Nat.zero_le _)
  | succ q ih =>
    rcases ih.next_or_paid with l|⟨_,_,k⟩
    · exact l
    rw [k.invoice] at e
    contradiction

theorem absent_invoice (e : S.Quiet J E t (t.length+1)) : S.invoice J E t=none := by
  cases a : S.invoice J E t with
  | none => rfl
  | some u =>
    obtain ⟨j,b⟩ := u
    obtain ⟨i,u⟩ := invoice_ok a
    exact False.elim (e u.1 (Nat.lt_succ_of_le u.1.positive.2))

def levy (T : Action α M V) (t : Tape α M D d) (v amount : V) : V :=
  T.plus (T.act v (Tape.prod T t)) amount

def value (S : RegisterState α M V D₀ b Aux g.d)
    (J : Dispatching F) (E : Ledger F) (t : Incidence.Program α M V D₀ b Aux g.d) (v : V) : V :=
  match _e : S.invoice J E t with
  | none => levy T t v (J.balance S.past t)
  | some (j,d) =>
    let z := levy T (t.take j) v d.amount
    if d.plan.mode=Pay.Mode.terminalV then z
    else value (S.advance F t j d.plan) J E (t.drop j) z
termination_by t.length
decreasing_by
  obtain ⟨_,u⟩ := invoice_ok _e
  have := u.1.positive
  rw [List.length_drop]
  omega

theorem free_value (e : S.Quiet J E t (t.length+1)) (y : V) :
    S.value J E t y=levy T t y (J.balance S.past t) := by
  rw [value]
  split
  · rfl
  next u => rw [absent_invoice e] at u;contradiction

theorem Due.value (h : S.Due J E t i j d₀) (y : V) :
    S.value J E t y=
      if d₀.plan.mode=Pay.Mode.terminalV then levy T (t.take j) y d₀.amount
      else (S.advance F t j d₀.plan).value J E (t.drop j)
        (levy T (t.take j) y d₀.amount) := by
  rw [Dossier.value]
  split
  · next u => rw [h.invoice] at u;contradiction
  next j₀ d₁ u =>
    rw [h.invoice] at u
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj u)
    rfl

end Dossier
end
end GSH.Mixed.Cold

