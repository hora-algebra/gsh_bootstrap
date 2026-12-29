module

public import GSH.Mixed.Frontier
public import GSH.Mixed.Geom.RoleSigns

@[expose] public section

/-!
Geometry consumed in verifying one agreement. Only the
coordinates of the first visit can differ by a displacement
which is not the displacement of the two visible cuts.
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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

structure Horizon (E : Ledger F)
    (w v : Journal α M (Record D₀ M V b Aux) g.d)
    (q q' j j' l l' r r' : Nat) : Prop where
  old : Frontier E w q
  new : Frontier E v q'
  seals : RoleSeam L (erase w) (erase v) j j' q q'
  split : NoSplit L (erase w) q ↔ NoSplit L (erase v) q'
  phase : EqAt U ((j':Int)-j) q q'
  west : EchoTable.before F w q=EchoTable.before F v q'
  oldPending : Pending w q
  newPending : Pending v q'
  root : (F.changed w).next q+j'=(F.changed v).next q'+j
  roads : Routes (F.changed w) (F.changed v) ((F.changed w).next q) ((F.changed v).next q')
  part : Parted F w v l l' r r'
  align : r+j'=r'+j
  later : (F.changed w).next q≤r
  early : block (F.changed w) r≤block (F.changed w) q+10000
  size : b≤L

namespace Horizon
variable (h : Horizon E w v q q' j j' l l' r r')

theorem symm (h : Horizon E w v q q' j j' l l' r r') :
    Horizon E v w q' q j' j l' l r' r := by
  have aux {f : Line} {i : Nat} (u : Attend f i) (v : Attend f (f.next i)) :
      block f (f.next i)=block f i+1 := by
    obtain ⟨y,m,k⟩ := u
    have e : f.chart.step (f.pick 0) (m+1)=f.next i := by rw [Chart.step_succ,k];rfl
    unfold block
    rw [f.visit e v.1,f.visit k y]
  refine ⟨h.new,h.old,?_,h.split.symm,?_,h.west.symm,h.newPending,h.oldPending,
    h.root.symm,h.roads.symm,h.part.symm,h.align.symm,?_,?_,h.size⟩
  · rcases h.seals with ⟨k,x,y⟩|⟨a,c,o⟩
    · exact .inl ⟨k.symm,y,x⟩
    · exact .inr ⟨c,a,o.symm⟩
  · have d := h.phase
    unfold EqAt at d ⊢
    have z := Mix.Residues.congr_add (u:=((j':Int)-j)) d rfl
    rw [Int.sub_add_cancel] at z
    rw [show (q:Int)-(j-j')=q+((j':Int)-j) by omega]
    exact z.symm
  · have := h.root;have := h.align;have := h.later;omega
  · obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le h.later
    have a := h.roads.count n
    rw [←e,show (F.changed v).next q'+n=r' by have := h.root;have := h.align;omega] at a
    have := aux h.old.here h.roads.left
    have := aux h.new.here h.roads.right
    have := h.early
    omega

end Horizon
end
end GSH.Mixed.Cold
