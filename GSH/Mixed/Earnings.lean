module

public import GSH.Mixed.Ink

@[expose] public section

/-!
All entered episodes, including those at a donor or after
a receipt, use the same absolute settlement semantics. No
finiteness restriction on the donor word is necessary.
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

variable (read : ((J.press E A phi).agenda.queries L).Reader)
    (test : ((J.press E A phi).agenda.queries L).Tests)
    (cover : Covered J E A) (laws : Laws T)
include test cover

include laws in
theorem Arrived.total {S : RegisterState α M V D₀ b Aux g.d}
    {t : Incidence.Program α M V D₀ b Aux g.d} (h : Arrived J E S t) (z : V) :
    read.pass T (read.C.act (erase S.past),z) t=
      (read.C.act (erase S.past++t),S.value J E t z) := by
  cases hi : S.invoice J E t with
  | none =>
    have q := uncovered hi
    rw [free_value q]
    exact read.total test laws (h.closed cover q) z
  | some r =>
    obtain ⟨j,d⟩ := r
    obtain ⟨i,due⟩ := invoice_ok hi
    rw [due.value]
    by_cases endAt : d.plan.mode=Pay.Mode.terminalV
    · have eq := (due.1.end_eq endAt).1
      have a : Arrived J E S (t++[]) := by simpa
      have b : S.Due J E (t++[]) i t.length d := by simpa [eq] using due
      rw [ite_eq_left endAt,eq,List.take_length]
      exact read.total test laws (a.payment cover b) z
    rw [ite_eq_right endAt]

    have f : Arrived J E S (t.take j++t.drop j) := by rw [List.take_append_drop];exact h
    have p : S.Due J E (t.take j++t.drop j) i (t.take j).length d := by
      rw [List.length_take,Nat.min_eq_left due.1.positive.2,List.take_append_drop];exact due
    have e := read.total test laws (f.payment (phi:=phi) cover p) z
    have a := Arrived.total (h.paid due endAt) (levy T (t.take j) z d.amount)
    rw [advance_erase,List.append_assoc,List.take_append_drop] at a
    conv => lhs;rhs;rw [←List.take_append_drop j t]
    rw [Inquiry.Reader.pass_append,e];exact a
termination_by t.length
decreasing_by
  have := due.1.positive
  rw [List.length_drop]
  omega

theorem Waiting.run (h : Waiting J E t y S x) (last : y≠[]) (z : V) :
    read.pass T (read.C.act (erase S.past),z) x=
      (read.C.act t,T.act z (Tape.prod T x)) := by
  conv => rhs;lhs;rw [←h.place]
  exact read.empty_span test (h.arrived.silent cover h.quiet last) z


end Dossier
end
end GSH.Mixed.Cold

