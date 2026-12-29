module

public import GSH.Mixed.Geom.HorizonPilot

@[expose] public section

/-! At a translated low slot, the actual announcement has the
shifted meaning, for both normalized names and the weak flag. -/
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

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}


namespace MiddleShift
variable (e : MiddleShift a a' j j')
include e

theorem norm_row : RowsAt U ((j':Int)-j) a.norm.row a'.norm.row := by
  have v := residue_pair e.right_eq a.norm_ok.right a'.norm_ok.right
  rw [PortRef.row,PortRef.row,←a.norm_ok.saved,←a'.norm_ok.saved,
    ←a.norm_ok.kind,←a'.norm_ok.kind,←e.kind,
    ←show {a.saved with extra:=a'.saved.extra}=a'.saved from e.data]
  exact v.finish a.saved _

theorem norm_column : ColumnsAt U ((j':Int)-j) a.norm.column a'.norm.column := by
  have v := residue_pair e.left a.norm_ok.left a'.norm_ok.left
  rw [PortRef.column,PortRef.column,←a.norm_ok.saved,←a'.norm_ok.saved,
    ←a.norm_ok.kind,←a'.norm_ok.kind,←e.kind,
    ←show {a.saved with extra:=a'.saved.extra}=a'.saved from e.data]
  exact v.start a.saved _

end MiddleShift

namespace Horizon
variable (h : Horizon E w v q q' j j' l l' r r')
include h

theorem slot (own : a.Own c L (erase w)) (after : q<a.output) :
    ∃ a' c', a'.Own c' L (erase v) ∧ q'<a'.output ∧
      MiddleShift a a' j j' ∧ MiddleShift c c' j j' ∧
      SignalAt U ((j':Int)-j) (E.announce w a.output) (E.announce v a'.output) := by
  obtain ⟨a',c',new,pos,e,f⟩ := h.linked own after
  refine ⟨a',c',new,pos,e,f,?_⟩
  rw [(E.low_at h.old.ok own).1,(E.low_at h.new.ok new).1]
  exact ⟨⟨Iff.rfl,Iff.rfl,rfl,⟨h.pilot own new after pos e f,
    h.symm.pilot new own pos after e.symm f.symm⟩,fun _ => f.norm_row⟩,
    fun _ => e.norm_column⟩

end Horizon
end
end GSH.Mixed.Cold

