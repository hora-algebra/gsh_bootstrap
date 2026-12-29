module

public import GSH.Mixed.Incoming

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



theorem Granted.span_positive (h : S.Granted J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    0<S.span F t j := by
  have c := elapsed_pos (P:=F.changed (S.script t)) (h.ordinary o).2.1
  rw [span,capElapsed,ite_eq_left h.valid]
  have := p.L.window
  omega

namespace Phase
variable (h : Phase J E v S w t) (a : S.Due J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV)
include h a o

theorem sourced_old (touched : S.aperture F t j d₀.plan m=some packet)
    (old : S.span F t j≤m) (h₀ : Sourced F v S) :
    Origin F v (S.position t j) m packet := by
  have read := (after_cut touched).2
  rw [uncut,Pay.Tape.advance,ite_eq_right (Nat.not_lt.mpr old)] at read
  have room := (registered touched).2
  have pos := a.1.span_positive o
  obtain ⟨r,z,att,le,wrote,ok,rfl,fresh⟩ := h₀ read
  have y := (a.1.ordinary o).2.1
  have c : block (F.changed v) S.first≤block (F.changed v) (S.position t j) :=
    Line.label_mono _ (Nat.le_of_lt y)
  refine ⟨r,z,att,by omega,?_,ok,rfl,?_⟩
  · have := h.span_edge a o
    omega

  intro b k e v
  by_cases a₁ : b≤S.first
  · exact fresh b k a₁ v
  have := h.no_between a o (by omega) v e (fun g => by
    have := erased_prior touched g
    omega)
  omega

theorem dispatch (h₀ : Sourced F v S)
    (touched : S.aperture F t j d₀.plan m=some packet) :
    Origin F v (S.position t j) m packet := by
  by_cases up : m<S.span F t j
  · exact h.sourced_fresh a o touched up
  exact h.sourced_old a o touched (Nat.le_of_not_gt up) h₀

theorem keep (h₀ : Sourced F v S) : Sourced F v (S.advance F t j d₀.plan) := by
  intro m p₀ k
  rw [advance_first]
  exact h.dispatch a o h₀ (from_cache k)
end Phase

theorem Entire.caches (h : Entire J E v) (u : Arrived J E S t)
    (e : erase v=erase S.past++t) : Sourced F v S := by
  induction u with
  | start =>
    intro m p₀ noted
    rw [table,Register.reveal] at noted
    split at noted <;> contradiction
  | paid y k o ih =>
    rw [advance_erase,List.append_assoc,List.take_append_drop] at e
    obtain ⟨_,a⟩ := h.entered y e
    exact a.keep k o (ih e)

end Dossier
end
end GSH.Mixed.Cold

