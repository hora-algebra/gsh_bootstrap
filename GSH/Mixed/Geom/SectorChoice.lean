module

public import GSH.Mixed.Geom.SectorRange

@[expose] public section

/-! Select an actual sender and an actual ready recipient in the
interior of the newly numbered episode. -/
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

theorem crossing (fin : F.Final) (hv : Listed V) (res : Reserves J)
    (entire : Entire J E v) (cat : Beacon.Catalog p) (history : Nat → Nat → Option Nat)
    (usable : c'<F.stop (erase v))
    (room : (F.line (erase v)).clock s.δ c+
      windowNeeded p E.times.near E.times.terminal extra*s.δ<
      (F.line (erase v)).clock s.δ c') :
    ∃ (live : 0<count (F.changed v)) (j q : Nat) (post : Option Nat),
      Chosen cat U (visits F v live history) (selection J E v s₀ Θ η)
        (terms J E v fin hv) s.δ E.times.near j q post ∧
      readyRight J E v live history q post ∧
      q+extra<count (F.changed v) ∧
      c<(visits F v live history).time j ∧
      (visits F v live history).time j<(visits F v live history).time q ∧
      (visits F v live history).time q<c' := by
  let length := visitsNeeded p E.times.near E.times.terminal extra
  let line := F.line (erase v)
  obtain ⟨a,old,wide,enough,low,high⟩ := CorridorCost.high_margin
    (F.measured _ entire.segment.1) v (h:=p.L.H) (k:=length) usable room
  change a+length<count (F.changed v) at wide
  have live : 0<count (F.changed v) := by omega
  have inside : a+sweep p E.times.near+1+E.times.terminal<count (F.changed v) := by
    unfold length visitsNeeded at wide
    omega
  obtain ⟨q,lo,hi,j,post,sel,right⟩ := entire.real_choice (live:=live) (history:=history)
    fin hv res h.bounds cat h.pace old enough inside h.timing h.long
  have after : q+extra<count (F.changed v) := by unfold length visitsNeeded at wide;omega
  have stop : q≤a+length := by unfold length visitsNeeded;omega
  have cap : CorridorCost.price line v s.δ q<line.clock s.δ c' :=
    Nat.lt_of_le_of_lt (CorridorCost.mono stop) high
  have span := sel.selected.band.2
  refine ⟨live,j,q,post,sel,right,after,?_,?_,CorridorCost.before cap⟩
  · exact CorridorCost.high_early lo low span
  exact (F.changed v).chart.strict_time sel.selected.before _

end HighRange
end
end GSH.Relocation

