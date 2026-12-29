module

public import GSH.Mixed.VCarry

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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}


namespace Parted
variable (h : Parted F w v l l' r r')
include h


theorem closing
    (pos : r≤i) (eq : i+r'=i'+r)
    (a₀ : (E.announce w i).isSlot) :
    (E.announce v i').isSlot ∧ (E.announce v i').present ∧
      ColumnsAt U ((r':Int)-r) (E.announce w i).column (E.announce v i').column := by
  obtain ⟨_,_,z⟩ := E.slot.mp a₀
  obtain ⟨a,c,d,rfl,_⟩ := PortRef.Owned.spots z
  obtain ⟨a',c',k,e,f⟩ := h.own d (Nat.le_trans pos d.owned.order.1)
  rw [show i'=a'.output by have := e.output;omega,
    (E.low_at h.ok d).1,(E.low_at h.valid k).1]
  exact ⟨trivial,trivial,e.normalized.column⟩

theorem relayColumn
    (ok : Equipped J E) (pos : r≤i) (eq : i+r'=i'+r)
    (written : (E.announce w i).present) :
    (E.announce v i').present ∧
      (Queue.kind (E.announce w i)=Queue.kind (E.announce v i')) ∧
      ColumnsAt U ((r':Int)-r) (E.announce w i).column (E.announce v i').column := by
  by_cases low : (E.announce w i).isSlot
  · obtain ⟨u,z,m⟩ := h.closing pos eq low
    exact ⟨z,by simp only [Queue.kind,low,u,ite_true],m⟩
  have a : Attend (F.changed w) i := Classical.byContradiction fun bad =>
    by rw [E.quiet low bad] at written;exact written
  have v₀ := (h.attend pos eq).mp a
  have k := ok.stable h.suffix (h.map eq) (by have := h.wide;omega)
  rw [E.high_at h.ok a,E.high_at h.valid v₀]
  rw [show (r':Int)-r=(l':Int)-l by have := h.aligned;omega]
  exact ⟨trivial,rfl,k.signs.2⟩


end Parted
end
end GSH.Mixed.Cold
