module

public import GSH.Mixed.Offers

@[expose] public section

/-!
The actual ledger supplies all the comparisons, including all
probes made at zero-width steps and at the installation. It
remains to read each independent request and the fallback.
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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Almanac
namespace Ledger
variable (E : Ledger F)

open Journal
variable {t x y z : Incidence.Program α M V D₀ b Aux g.d}

variable {K Y : Type}

theorem inspect (w : Journal α M (Record D₀ M V b Aux) g.d) (o : Message.Old p)
    (r : Incidence.Program α M V D₀ b Aux g.d → Nat → Hot.Request K Y V)
    (fallback : Incidence.Program α M V D₀ b Aux g.d → V) :
    Inspection (fun t => E.book w t o (r t) (fallback t)) := by
  refine ⟨fun _ => rfl,fun _ => rfl,Observable.fixed (Message.old o),E.signal_pos w,?_,
    E.late_span w⟩
  apply (E.final_span w).iff
  intro t i j _ _
  exact Nat.succ_inj.symm

end Ledger

abbrev Requests (A K Y V : Type) := List A → Nat → Hot.Request K Y V

structure Issuance {A K Y V : Type} (r : Requests A K Y V) : Prop where
  within : ∀ t i, (r t i).pos ≤ t.length
  fresh : Span (fun t i j => (r t (i+1)).pos=j)
  installed : Pos (fun t j => (r t 0).pos=j)
  fields : Pos (fun t i => readReq (r t (i+1)))
  old : Observable (fun t => readReq (r t 0))

namespace Issuance
open Hot.Agenda (key)
variable {A K Y W : Type} {r' : Requests A K Y W} (h : Issuance r')
include h

theorem destinations (b : Bool) : Span (fun t i j => (r' t (Hot.Agenda.key b i)).pos=j) := by
  cases b
  · exact h.fresh
  exact h.installed.right

theorem values (b : Bool) : Pos (fun t i => readReq (r' t (Hot.Agenda.key b i))) := by
  cases b
  · exact h.fields
  exact Pos.word h.old

end Issuance

theorem Ledger.available {K Y : Type} (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (o : Message.Old p)
    {r : Incidence.Program α M V D₀ b Aux g.d → Nat → Hot.Request K Y V}
    {fallback : Incidence.Program α M V D₀ b Aux g.d → V}
    (h : Issuance r) (fin : Observable fallback) :
    Offers (fun t => E.book w t o (r t) (fallback t)) :=
  ⟨E.inspect w o r fallback,
    ⟨h.within,h.destinations,fun b => (h.values b).map (fun x => (x.general,x.terminal))⟩,
    fun b => by
      apply ((h.destinations b).two (h.values b).left (fun eq val =>
        if eq then some val else none)).congr
      intro t i j _ _
      by_cases a : (r t (Hot.Agenda.key b i)).pos=j <;>
        simp only [submitted,book,a,ite_true,ite_false],fin⟩

end
end GSH.Mixed.Cold
