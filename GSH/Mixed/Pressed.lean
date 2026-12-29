module

public import GSH.Mixed.ScanSame

@[expose] public section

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

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}

namespace Dispatching
variable (J E A)

def record (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Hot.Booklet p (Content p M V) (Publication p M V A) V :=
  E.book w t (u.held (headAt w))
    ((J.pages E w u).request F w (F.writer w A) (E.times.near+E.times.delay) t)
    (J.balance w t)

abbrev applyFor (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) := (J.pages E w u).Submitted F w t i j

variable {J E A}

theorem ordered_base :
    (J.pages E w u).draw t 0 j=some o ↔ j=0 ∧ u.ticket=some o := by
  simp only [pages,Screening.filter,Screening.test_eq,Screening.passAt,true_and,
    Source.shots,Source.initial]

theorem ordered_slot :
    (J.pages E w u).draw t (i+1) j=some o ↔
      E.permittedStart u.past (headAt w) (attach w t) (headAt w) (point w t i) ∧
      FirstGap t i ∧ FirstGap t j ∧ i≤j ∧
      J.all (attach w t) (point w t i) (point w t j)=some o := by
  simp only [pages,Screening.filter,Screening.test_eq,Screening.passAt,Ledger.gate,
    Source.shots,Source.first,source]

theorem possible (k : (J.pages E w u).draw t i j=some o) : J.Generated o := by
  cases i with
  | zero => exact .inl ⟨_,(ordered_base.mp k).2⟩
  | succ i =>
    obtain ⟨_,_,_,l,e⟩ := ordered_slot.mp k
    exact .inr ⟨_,_,_,point_order _ _ l,(bounds w t _).2,e⟩

theorem charge (k : J.applyFor E w u t i j d₀) :
    (J.record E A w u t).request i=
      Shots.report F w (F.writer w A) (E.times.near+E.times.delay) t i j d₀ :=
  k.writes

end Dispatching


open Almanac
namespace Similar
variable (h : Similar J E A w v)
include h

theorem same_draw (u : Start p M V) (i j : Nat) :
    (J.pages E w u).draw t i j=(J.pages E v u).draw t i j := by
  apply option_eq
  intro o
  cases i with
  | zero => rw [Dispatching.ordered_base,Dispatching.ordered_base]
  | succ i =>
    rw [Dispatching.ordered_slot,Dispatching.ordered_slot,h.pass]
    by_cases l : i≤j
    · rw [h.get.2.2.2.2.2.2.1.atCuts t l]
    simp only [l,false_and,and_false]

end Similar
end
end GSH.Mixed.Cold

