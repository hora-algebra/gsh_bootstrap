module

public import GSH.Mixed.Aperture

@[expose] public section

/-!
Exact success equivalence for arbitrary later fresh applications,
including first launches on the cut and terminal actions on zero
positions. No hypothesis about possible winners after them.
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

theorem same_ready {a b : Nat} {K : Type} {l : Pay.Limits}
    {e : Pay.Mode} {t : Pay.Tape K}
    (on : e≠Pay.Mode.terminalV → 0<a ∧ 0<b) :
    e.ready l a t=e.ready l b t := by
  cases e with
  | terminalV => rfl
  | _ =>
    obtain ⟨x,y⟩ := on nofun
    simp [Pay.Mode.ready,x,y]

theorem Prospective.later (h : S.Prospective J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) : S.first<S.position t j := by
  obtain ⟨_,_,_,u,rfl⟩ := h.applied
  exact Nat.lt_of_le_of_lt (bounds _ _ _).1 (u.ord o).2.2.1


namespace Outlook
variable (h : Outlook E S x S₁ t)
include h


theorem enabled (a : S₁.Prospective J E t (i+1) j d₀) :
    S.admitted F (x++t) (x.length+j) d₀.plan ↔ S₁.admitted F t j d₀.plan := by
  have e := h.aperture_same (fresh.mp a).1.fits
  rw [admitted,admitted,e]
  have z : d₀.plan.mode≠Pay.Mode.terminalV →
      0<S.span F (x++t) (x.length+j) ∧ 0<S₁.span F t j :=
    fun l => (h.span_pos (a.later l)).symm
  rw [same_ready z]

theorem grants :
    S.Granted J E (x++t) (x.length+i+1) (x.length+j) d₀ ↔
      S₁.Granted J E t (i+1) j d₀ := by
  rw [prospect,prospect,h.prospective]
  exact and_congr_right h.enabled

theorem funded (a : S₁.Granted J E t (i+1) j d₀) :
    S.aperture F (x++t) (x.length+j) d₀.plan=S₁.aperture F t j d₀.plan :=
  h.aperture_same (fresh.mp (prospect.mp a).1).1.fits

end Outlook

end Dossier
end
end GSH.Mixed.Cold

