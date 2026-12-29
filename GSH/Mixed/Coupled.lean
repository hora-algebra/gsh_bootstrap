module

public import GSH.Mixed.Earlier

@[expose] public section

/-!
Two operative histories on the same unmarked tape. A common
arrival (or the beginning) suffices for all subsequent steps.
The words of paid tags may differ at that arrival and throughout
the earlier prefix. Counts agree only up to translation.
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



structure Coupled (F : Almanac T R s C L (Record D₀ M V b Aux)) (r : Nat)
    (w v : Journal α M (Record D₀ M V b Aux) g.d) : Prop where
  text : erase w=erase v
  start : r=0 ∨ Attend (F.changed w) r ∧ Attend (F.changed v) r
  after : ∀ i, r<i → (Paid w i ↔ Paid v i)

namespace Coupled
variable (h : Coupled F r w v)
include h

theorem symm : Coupled F r v w :=
  ⟨h.text.symm,h.start.imp id And.symm,fun _ l => (h.after _ l).symm⟩

theorem size : headAt w=headAt v := by rw [←erase_head,h.text,erase_head]

theorem valid : Almanac.permitted L w ↔ Almanac.permitted L v := by
  unfold Almanac.permitted;rw [h.text]

theorem site : Alive (F.changed w) i ↔ Alive (F.changed v) i := by
  simp only [Alive,Almanac.changed,route,h.text]

theorem cost (δ i : Nat) : (F.changed w).clock δ i=(F.changed v).clock δ i := by
  simp only [Almanac.changed,Journal.cost,h.text]

theorem common : (F.changed w).Common (F.changed v) r := by
  unfold Almanac.changed
  rw [h.text]

  refine ⟨rfl,fun _ _ _ => rfl,?_,fun _ _ => rfl,rfl⟩
  intro i l _
  simp only [route,propext (h.after _ l)]

theorem same_all (z : r=0) : F.changed w=F.changed v := by
  have paid : Paid w=Paid v := by
    funext i
    apply propext
    by_cases a : i=0
    · exact iff_of_false (fun y => by have := y.bounds.1;omega) (fun y => by have := y.bounds.1;omega)
    exact h.after _ (by omega)
  unfold Almanac.changed route
  simp only [paid,h.text]

theorem count (f : r≤i) :
    block (F.changed w) i + block (F.changed v) r =
      block (F.changed v) i + block (F.changed w) r := by
  rcases h.start with z|⟨a,b⟩
  · rw [h.same_all z]
  have s := Line.Through.blocks (Or.inl a.2 : (F.changed w).Through _ r) a.1 f
  have t := Line.Through.blocks (Or.inl b.2 : (F.changed v).Through _ r) b.1 f
  rw [h.common.label (Nat.le_refl _)] at s
  unfold block
  omega

theorem offset (f : r≤i) (g : r≤j) :
    block (F.changed w) i + block (F.changed v) j =
      block (F.changed v) i + block (F.changed w) j := by
  have := h.count f
  have := h.count g
  omega

theorem near (f : r≤i) (g : r≤j) (n : Nat) :
    block (F.changed w) i≤block (F.changed w) j+n ↔
      block (F.changed v) i≤block (F.changed v) j+n := by
  have := h.offset f g
  omega

theorem attend (f : r≤i) : Attend (F.changed w) i ↔ Attend (F.changed v) i := by
  rcases h.start with z|⟨a,b⟩
  · rw [h.same_all z]
  constructor
  · intro l
    obtain ⟨q,k,e⟩ := Orbit.suffix a l f
    rw [h.common.stop] at q
    rw [h.common.orbit (Nat.le_refl _)] at e
    exact Orbit.add b ⟨q,k,e⟩
  intro l
  obtain ⟨q,k,e⟩ := Orbit.suffix b l f
  rw [←h.common.stop] at q
  rw [←h.common.orbit (Nat.le_refl _)] at e
  exact Orbit.add a ⟨q,k,e⟩

theorem age (f : r≤i) (g : i≤j) :
    elapsed (F.changed w) i j=elapsed (F.changed v) i j := by
  have z := Nat.le_trans f g
  have := h.offset f z
  rw [elapsed,elapsed,propext (h.attend z)]
  split <;> omega

theorem shorten (l : r≤q) (a : Attend (F.changed w) q) : Coupled F q w v :=
  ⟨h.text,.inr ⟨a,(h.attend l).mp a⟩,fun _ t => h.after _ (Nat.lt_of_le_of_lt l t)⟩

end Coupled

end
end GSH.Mixed.Cold
