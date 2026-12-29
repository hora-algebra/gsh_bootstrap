module

public import GSH.Mixed.Duration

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



def Origin (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q age : Nat)
    (packet : Pay.Packet (Content p M V)) :=
  ∃ i z, Attend (F.changed v) i ∧ i≤q ∧
    block (F.changed v) i+age=block (F.changed v) q ∧
    F.readPost (erase v) i=some z ∧ packet=Register.emit Content.target (.inl z) ∧
    ∀ r, i<r → r≤q → ¬Paid v r

def Sourced (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d)
    (S : RegisterState α M V D₀ b Aux g.d) :=
  ∀ ⦃m packet⦄, S.table m=some packet → Origin F v S.first m packet

theorem Origin.zero (z : Cached p M V) (a : Attend (F.changed v) i)
    (w : F.readPost (erase v) i=some z) :
    Origin F v i 0 (Register.emit Content.target (.inl z)) :=
  ⟨i,z,a,Nat.le_refl _,rfl,w,rfl,fun _ h g => False.elim (Nat.not_le_of_gt h g)⟩

theorem general_width (z : Mandate p M V) (g : z.aim.general) : z.mode.width p.L=1 := by
  cases z with
  | high a t => cases t <;> first | rfl | contradiction
  | low a k t => cases t <;> first | rfl | contradiction

theorem after_cut {K : Type} {table : Pay.Tape K} {item : Pay.Packet K}
    (ok : Pay.Tape.cut k table m=some item) : m<k ∧ table m=some item := by
  rw [Pay.Tape.cut] at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  contradiction

theorem from_cache (h : (S.advance F t j z₀).table m=some packet) :
    S.aperture F t j z₀ m=some packet := by
  rw [installed_table] at h
  cases c : S.install F t j z₀ with
  | none => rw [c] at h;exact (after_cut h).2
  | some x =>
    cases x with
    | h => rw [c] at h;exact h
    | v => rw [c] at h;exact (after_cut h).2

theorem erased_prior (h : S.aperture F t j z₀ m=some packet)
    (e : z₀.aim.general) : m=0 := by
  have hi := (after_cut h).1
  rw [general_width z₀ e] at hi
  omega

theorem Phase.span_edge (h : Phase J E v S w t) (a : S.Due J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    S.span F t j=min p.L.d
      (block (F.changed v) (S.position t j)-block (F.changed v) S.first) := by
  rw [span,capElapsed,ite_eq_left a.1.valid,h.span_count a o]

end Dossier
end
end GSH.Mixed.Cold

