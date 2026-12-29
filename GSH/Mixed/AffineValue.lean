module

public import GSH.Mixed.Earnings

@[expose] public section

/-!
An installed state at a clear prefix may be assigned any observer,
including values outside the image of the prefix product. Previous
calculations before the most recent payment are then irrelevant.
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

def resume (S : RegisterState α M V D₀ b Aux g.d)
    (J : Dispatching F) (E : Ledger F)
    (x y : Incidence.Program α M V D₀ b Aux g.d) (z : V) : V :=
  T.plus (T.act z (Tape.prod T y)) (S.value J E (x++y) T.zero)

theorem value_shift (J : Dispatching F) (E : Ledger F) (laws : Laws T)
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (a b : V) :
    S.value J E t (T.plus a b)=
      T.plus (T.act a (Tape.prod T t)) (S.value J E t b) := by
  cases hi : S.invoice J E t with
  | none =>
    rw [free_value (uncovered hi),free_value (uncovered hi),levy,levy,T.distrib,T.assoc]
  | some r =>
    obtain ⟨j,d⟩ := r
    obtain ⟨i,due⟩ := invoice_ok hi
    rw [due.value,due.value]
    by_cases endAt : d.plan.mode=Pay.Mode.terminalV
    · rw [ite_eq_left endAt,ite_eq_left endAt,(due.1.end_eq endAt).1,List.take_length,
        levy,levy,T.distrib,T.assoc]

    rw [ite_eq_right endAt,ite_eq_right endAt,levy,levy,T.distrib,T.assoc,
      value_shift J E laws _ (t.drop j) _,T.action,←Tape.prod_append laws,List.take_append_drop]
termination_by t.length
decreasing_by
  have := due.1.positive
  rw [List.length_drop]
  omega

theorem follows (S : RegisterState α M V D₀ b Aux g.d)
    (J : Dispatching F) (E : Ledger F)
    (x y : Incidence.Program α M V D₀ b Aux g.d)
    (laws : Laws T) (z : V) :
    S.resume J E x y (T.act z (Tape.prod T x))=S.value J E (x++y) z := by
  rw [resume,T.action,←Tape.prod_append laws]
  simpa only [T.origin] using (value_shift J E laws S (x++y) z T.zero).symm

end Dossier
end
end GSH.Mixed.Cold

