module

public import GSH.Mixed.Geom.SectorChoice

@[expose] public section

/-! Reach an interior site via the extended line, using the actual
terminal convention only once a site is known. -/
set_option autoImplicit false
namespace GSH.Relocation
open GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Avoider GSH.Recall GSH.Mixed.Cold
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

open GSH.Dispatch Cold.Dossier
variable {fin : F.Final} {hv : Listed V}
  {s₀ : GSH.Control.Scales} {Θ η budget extra window : Nat}
  {K : Geom.Control R} {word : Word α}
  {o : Geom.Run α → Geom.Prior → Record D₀ M V b Aux}
  {P Q Z : Incidence.Program α M V D₀ b Aux g.d}
  {a a' c c' i' l : Nat}

namespace HighRange
variable (h : HighRange E K s₀ Θ η budget extra)
include h

theorem fee (fin : F.Final) (wf : WellFormed L t) (past : c+Trial.reach g≤headAt t)
    (power : PowerBound R t c (c+Trial.reach g)) :
    ∃ a, a<c+Trial.reach g ∧ a<F.stop t ∧
      (F.line t).clock s.δ c+windowNeeded p E.times.near E.times.terminal extra*s.δ<
        (F.line t).clock s.δ a := by
  let fee := windowNeeded p E.times.near E.times.terminal extra
  let d := c+stripLength s g C (4000*g.base) fee
  have bound : d+stripWidth s g C (4000*g.base)≤c+Trial.reach g := by
    have a : inwardSpace s g C fee := h.scan
    unfold inwardSpace at a
    unfold d
    omega
  let B := F.extended t wf
  have stop : B.stop=headAt t+1 := rfl
  obtain ⟨j,site,lo,hi⟩ := PowerBound.site (A:=B) power (i:=d)
    (Nat.le_add_right ..) bound (by omega)
  have live : j<F.stop t := fin.available wf (show j≤headAt t by omega) site
  exact ⟨j,hi,live,PowerBound.paid (A:=F.actual t wf) power (Nat.le_of_lt hi)
    (Nat.le_of_lt live) (show d≤j by omega)⟩

theorem visit (fin : F.Final) (hv : Listed V) (res : Reserves J)
    (entire : Entire J E v) (cat : Beacon.Catalog p) (history : Nat → Nat → Option Nat)
    (past : c+Trial.reach g≤headAt (erase v))
    (power : PowerBound R (erase v) c (c+Trial.reach g)) :
    ∃ (live : 0<count (F.changed v)) (j q : Nat) (post : Option Nat),
      Chosen cat U (visits F v live history) (selection J E v s₀ Θ η)
        (terms J E v fin hv) s.δ E.times.near j q post ∧
      readyRight J E v live history q post ∧
      q+extra<count (F.changed v) ∧
      c<(visits F v live history).time j ∧
      (visits F v live history).time j<(visits F v live history).time q ∧
      (visits F v live history).time q<c+Trial.reach g := by
  obtain ⟨a,limit,live,cost⟩ := h.fee fin entire.segment.1 past power
  obtain ⟨ok,j,q,post,chosen,ready,far,lo,lt,hi⟩ :=
    h.crossing fin hv res entire cat history live cost
  exact ⟨ok,j,q,post,chosen,ready,far,lo,lt,Nat.lt_trans hi limit⟩

end HighRange
end
end GSH.Relocation

