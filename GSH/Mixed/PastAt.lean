module

public import GSH.Mixed.Choir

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

namespace Choir
variable (h : Choir E w v r r')
include h

theorem later (i j k : Nat) :
    block (F.changed w) (r+i)≤block (F.changed w) (r+j)+k ↔
    block (F.changed v) (r'+i)≤block (F.changed v) (r'+j)+k := by
  have := h.offset i
  have := h.offset j
  omega

theorem obstruction (e : (E.announce w (r+i)).present) (j : Nat) :
    E.obstruction w (r+j) (r+i) ↔ E.obstruction v (r'+j) (r'+i) := by
  have z := h.voice i
  simp only [Ledger.obstruction,h.valid,h.other,true_and,
    (h.raw j).equal (z.column e),h.later,z.slot,Nat.add_le_add_iff_left,←Nat.not_le]

theorem licensed (e : (E.announce w (r+i)).present) (a : Replacement p) :
    E.permittedStart a r w r (r+i) ↔ E.permittedStart a r' v r' (r'+i) := by
  have eq : block (F.changed w) (r+i)-block (F.changed w) r=
      block (F.changed v) (r'+i)-block (F.changed v) r' := by
    have := h.offset i
    omega
  have b : (∃ k, r≤k ∧ k≤r+i ∧ E.obstruction w k (r+i)) ↔
      (∃ k, r'≤k ∧ k≤r'+i ∧ E.obstruction v k (r'+i)) := by
    constructor
    · rintro ⟨k,z,y,x⟩
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le z
      exact ⟨r'+n,Nat.le_add_right ..,by omega,(h.obstruction e n).mp x⟩
    rintro ⟨k,z,y,x⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le z
    exact ⟨r+n,Nat.le_add_right ..,by omega,(h.obstruction e n).mpr x⟩
  simp only [Ledger.permittedStart,b,Ledger.archive,h.valid,h.other,eq,(h.voice i).archived e]

end Choir
end
end GSH.Mixed.Cold
