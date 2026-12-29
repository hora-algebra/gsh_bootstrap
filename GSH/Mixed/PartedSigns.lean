module

public import GSH.Mixed.PartedPost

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


theorem residue_pair {x₁ x₂ y₁ y₂ : Int} (a : EqAt U δ x₁ y₁)
    (h : EqAt U 0 x₁ x₂) (g : EqAt U 0 y₁ y₂) : EqAt U δ x₂ y₂ :=
  (EqAt.zero.mp h).symm.trans
    ((show x₁%U.total=(y₁-δ)%U.total from a).trans
      (Mix.Residues.congr_sub (EqAt.zero.mp g) rfl))

namespace PortRef.Shift
variable (e : a.Shift a' r r')
include e

theorem same : Same ((r':Int)-r) a a' := by
  refine ⟨e.data,?_,?_⟩
  · rw [e.left];exact EqAt.move ..
  rw [e.right];exact EqAt.move ..

theorem normalized : Same ((r':Int)-r) a.norm a'.norm :=
  ⟨e.data,residue_pair e.same.left a.norm_ok.left a'.norm_ok.left,
    residue_pair e.same.right a.norm_ok.right a'.norm_ok.right⟩

theorem dest_shift : a'.dest=a.dest+((r':Int)-r) := by
  rw [right_bias,right_bias,e.data]
  have := e.output
  omega

theorem origin_shift : a'.origin=a.origin+((r':Int)-r) := by
  rw [left_bias,left_bias,e.data]
  have := e.input
  omega

theorem goal (g : c.Shift c' r r') (old : a.Own c L t) (new : a'.Own c' L t')
    (pos : 0<L) : ItemAt U ((r':Int)-r) (a.item c).goal (a'.item c').goal := by
  rw [old.blend pos,new.blend pos]
  exact e.same.target g.same

end PortRef.Shift

namespace Parted
variable (h : Parted F w v l l' r r')
include h


theorem raw (i : Nat) :
    PastAt ((r':Int)-r) (PortRef.normalized L (erase w) (r+i))
      (PortRef.normalized L (erase v) (r'+i)) := by
  cases e : PortRef.normalized L (erase w) (r+i) with
  | some z =>
    obtain ⟨a,k,p,rfl⟩ := PortRef.reads_norm e
    obtain ⟨a',o,f⟩ := h.known k (by omega)
    rw [show r'+i=a'.output by have := f.output;omega,o.norm F.length_pos]
    exact f.normalized.row
  | none =>
    cases y : PortRef.normalized L (erase v) (r'+i) with
    | some z =>
      obtain ⟨a,k,p,rfl⟩ := PortRef.reads_norm y
      obtain ⟨a',o,f⟩ := h.symm.known k (by omega)
      rw [show r+i=a'.output by have := f.output;omega,o.norm F.length_pos] at e
      contradiction
    | none => trivial

end Parted
end
end GSH.Mixed.Cold
