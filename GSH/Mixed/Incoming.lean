module

public import GSH.Mixed.Origin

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

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}



namespace Phase
variable (h : Phase J E v S w t) (a : S.Due J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV)
include h a o

theorem prior_site (l : S.first≤r) (u : r<S.position t j) :
    Attend (F.changed (S.script t)) r ↔ Attend (F.changed v) r := by
  have k := local_lt (w:=S.past) (a.1.ordinary o).1 u l
  have e := receives (w:=S.past) l
    (Nat.le_trans (Nat.le_of_lt u) (bounds S.past t j).2)
  exact h.present (a.2.down k) l (Nat.le_of_eq e.2.symm)

theorem prior_age (u : Attend (F.changed (S.script t)) r)
    (l : S.first≤r) (p : r<S.position t j) :
    block (F.changed v) r+elapsed (F.changed (S.script t)) r (S.position t j)=
      block (F.changed v) (S.position t j) := by
  have k := local_lt (w:=S.past) (a.1.ordinary o).1 p l
  have e := receives (w:=S.past) l
    (Nat.le_trans (Nat.le_of_lt p) (bounds S.past t j).2)
  have past := h.aligned (a.2.down k) l (Nat.le_of_eq e.2.symm)
    ((h.prior_site a o l p).mp u).1

  have zu : block (F.changed v) S.first≤block (F.changed v) (S.position t j) :=
    Line.label_mono _ (Nat.le_trans l (Nat.le_of_lt p))
  have ne : block (F.changed (S.script t)) r≤
      block (F.changed (S.script t)) (S.position t j) :=
    Line.label_mono _ (Nat.le_of_lt p)
  have f := h.span_count a o
  have pos := elapsed_pos (P:=F.changed (S.script t)) (a.1.ordinary o).2.1
  unfold elapsed at *
  omega

theorem no_between (before : S.first≤r)
    (noted : Paid v r)
    (early : r≤S.position t j)
    (notCurrent : ¬d₀.plan.aim.general) : r=S.first := by
  have u := h.later.marked_hit h.held a o
  by_cases e : r=S.position t j
  · subst r
    exact (notCurrent (u.mp noted)).elim
  exact Nat.le_antisymm (h.hit_before a noted (by omega)) before

theorem sourced_fresh (touched : S.aperture F t j d₀.plan m=some packet)
    (new' : m<S.span F t j) :
    Origin F v (S.position t j) m packet := by
  have cut := (after_cut touched).2
  rw [uncut,Pay.Tape.advance,ite_eq_left new'] at cut
  obtain ⟨r,z,_,_,le,e,read,rfl⟩ := Almanac.witnessed cut
  rw [←h.word] at read
  rcases e with ⟨rfl,rfl⟩|⟨lt,y,l⟩
  · exact Origin.zero z (h.actual_visit a o) read

  have high : S.first<r := by
    apply Nat.lt_of_not_ge
    intro b
    have c : block (F.changed (S.script t)) r≤block (F.changed (S.script t)) S.first :=
      Line.label_mono _ b
    rw [span,capElapsed,ite_eq_left a.1.valid] at new'
    unfold elapsed at l new'
    omega
  have ge := Nat.le_of_lt high
  refine ⟨r,z,(h.prior_site a o ge lt).mp y,le,l ▸ h.prior_age a o y ge lt,read,rfl,?_⟩
  intro b k e v
  have nm := elapsed_pos (P:=F.changed (S.script t)) lt
  have := h.no_between a o (by omega) v e
    (fun g => Nat.ne_of_gt (l ▸ nm) (erased_prior touched g))
  omega
end Phase

end Dossier
end
end GSH.Mixed.Cold

