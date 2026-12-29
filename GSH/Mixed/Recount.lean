module

public import GSH.Mixed.Latest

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



theorem marked_once {Q : Line} (g : Alive Q i) (p : Paid v i) :
    Attend (route Q v) i := ⟨g.1,paid_site _ g p⟩

theorem consecutive {P : Line} (h : Cold.Pending w r) (g : Cold.Pending v r) :
    (route P w).Common (route P v) r := by
  refine ⟨rfl,fun _ _ _ => rfl,?_,fun _ _ => rfl,rfl⟩
  intro j b _
  simp [Journal.route,h j b,g j b]

theorem restamp {P Q : Line} (u : P.Common Q r)
    (a : Attend P r) (b : Attend Q r) (e : r≤i) :
    block P i+block Q r=block Q i+block P r := by
  have l := Line.Through.blocks (Or.inl a.2 : P.Through _ r) a.1 e
  have f := Line.Through.blocks (Or.inl b.2 : Q.Through _ r) b.1 e
  rw [u.label (Nat.le_refl _)] at l
  unfold block;omega

namespace Dossier
namespace Located
variable (h : Located J E v q S w x)
include h

theorem exposed :
    (F.changed (attach w (x++rest v q))).Exposed (F.changed v) q := by
  exact h.phase.later.uncovered h.phase.held h.waiting.quiet
    (Nat.le_of_eq h.stamp.symm) (by rw [←h.phase.route];exact h.live)

theorem adjust (e : Entire J E v) (a : r≤q) (y : Paid v r)
    (k : Paid (S.script (x++rest v q)) r) (n : Cold.Pending (S.script (x++rest v q)) r)
    (no : ∀ j, r<j → j≤q → ¬Paid v j) :
    block (F.changed (S.script (x++rest v q))) q + block (F.changed v) r =
      block (F.changed v) q + block (F.changed (S.script (x++rest v q))) r := by
  let t := x++rest v q
  have cons : Cold.Pending (attach w t) r := by
    intro j high
    rw [attach,full]
    by_cases low : j≤q
    · rw [←h.phase.later.marked_through h.phase.held h.waiting.quiet
        (show j≤S.position t _ from Nat.le_trans low (Nat.le_of_eq h.stamp.symm))]
      exact no j high low
    exact fun m => Nat.not_le_of_gt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_of_eq h.phase.held.length) h.after) (Nat.lt_of_not_ge low)) m.bounds.2
  have same := h.phase.later.marked_through h.phase.held h.waiting.quiet
    (Nat.le_trans a (Nat.le_of_eq h.stamp.symm))
  have mark : Paid (attach w t) r := (full _).mpr (same.mp y)

  have u := h.exposed
  unfold block
  rw [←u.label (u.pick 0) a,←u.label (u.pick 0) (Nat.le_refl _)]
  have r_live := h.phase.live.mp (e.paid y).arrival.alive
  have live : Alive (F.line (erase (attach w t))) r := h.phase.held.raw r_live
  rw [Almanac.changed,Almanac.changed,h.phase.held.same]
  exact restamp (consecutive n cons) (marked_once live k) (marked_once live mark) a

theorem fresh (e : Entire J E v)
    (k : ∀ i,i≤q → Paid v i → block (F.changed v) i+m≤block (F.changed v) q) :
    let u := S.script (x++rest v q)
    ∃ r, r≤q ∧ Cold.Pending u r ∧ (r=0 ∨ block (F.changed u) r+m≤block (F.changed u) q) := by
  obtain ⟨r,a,y,h₀,h₁⟩ := h.last_marker
  refine ⟨r,a,h₀,?_⟩
  rcases y with z|⟨u,g⟩
  · exact Or.inl z
  right
  have b := h.adjust e a u g h₀ h₁
  have c := k r a u
  omega

end Located

end Dossier
end
end GSH.Mixed.Cold

