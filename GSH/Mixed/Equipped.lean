module

public import GSH.Mixed.RearLow

@[expose] public section

/-! The precise local behavior needed of a stationary apparatus.
These properties depend only on the uncancelled physical board,
not on the candidate registers or the actual elected paths. -/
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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}


structure Preserves (J : Dispatching F) (E : Ledger F)
    (t t' : Incidence.Program α M V D₀ b Aux g.d) (i i' l l' : Nat) : Prop where
  signal : (F.steady J.S J.B t i).command=(F.steady J.S J.B t' i').command
  amount : (F.steady J.S J.B t i).amount=(F.steady J.S J.B t' i').amount
  first : F.firstAt J.S J.B t i+l'=F.firstAt J.S J.B t' i'+l
  both : F.okHigh J.S J.B t i ↔ F.okHigh J.S J.B t' i'
  signs : RowsAt U ((l':Int)-l) (E.voice.row t i) (E.voice.row t' i') ∧
    ColumnsAt U ((l':Int)-l) (E.voice.column t i) (E.voice.column t' i')

structure Equipped (J : Dispatching F) (E : Ledger F) : Prop where
  size : b≤L
  calibrated : Calibrated E
  stable : ∀ {t t' l l' i i'}, Late F t t' l l' → i+l'=i'+l → l+12*s.δ≤i →
    Preserves J E t t' i i' l l'


namespace Rear
variable (h : Rear E w v l l' r r' q q')
include h


theorem voices (ok₀ : Equipped J E) (i : Nat) :
    SignalAt U ((q':Int)-q) (E.announce w (q+i)) (E.announce v (q'+i)) ∧
    E.closeAt w (q+i)+q'=E.closeAt v (q'+i)+q := by

  have eq : q+i+r'=q'+i+r := by have := h.shift;omega
  by_cases slot : (E.announce w (q+i)).isSlot
  · obtain ⟨a,c,a',c',old,new,e,f,p,u⟩ := h.slot (Nat.le_add_right ..) eq slot
    rw [p,u]
    exact h.paired ok₀.size ok₀.calibrated (by omega) old new e f
  have no : ¬(E.announce v (q'+i)).isSlot := by
    intro s
    obtain ⟨a,c,a',c',_,new,_,_,_,u⟩ := h.symm.slot (Nat.le_add_right ..) eq.symm s
    exact slot (E.slot.mpr ⟨h.ok,_,by rw [u];exact new.owned⟩)
  rw [E.plain slot,E.plain no]
  refine ⟨?_,by omega⟩
  by_cases a : Attend (F.changed w) (q+i)
  · have k := ok₀.stable h.suffix (h.map eq) (by have := h.wide;have := h.early;omega)
    rw [E.high_at h.ok a,E.high_at h.valid ((h.endPart.routes.attend i).mp a)]
    rw [show (q':Int)-q=(l':Int)-l by have := h.shift;have := h.aligned;omega]
    exact ⟨⟨Iff.rfl,Iff.rfl,rfl,Iff.rfl,fun _ => k.signs.1⟩,fun _ => k.signs.2⟩
  rw [E.quiet slot a,E.quiet no (mt (h.endPart.routes.attend i).mpr a)]
  exact SignalAt.silent ..

theorem choir (ok₀ : Equipped J E) : Choir E w v q q' :=
  ⟨h.ok,h.valid,h.endPart.routes.count,fun i => (h.voices ok₀ i).1,
    fun i => (h.voices ok₀ i).2,h.endPart.raw⟩


end Rear
end
end GSH.Mixed.Cold
