module

public import GSH.Mixed.PartedSigns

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


structure Rear (E : Ledger F) (w v : Journal α M (Record D₀ M V b Aux) g.d)
    (l l' r r' q q' : Nat) : Prop extends Parted F w v l l' r r' where
  shift : q+r'=q'+r
  early : r≤q
  warm : block (F.changed w) r+E.radius+1≤block (F.changed w) q
  deep : (F.changed w).clock s.δ r + 101*s.δ ≤ (F.changed w).clock s.δ q
  visit : Attend (F.changed w) q


namespace Rear
variable (h : Rear E w v l l' r r' q q')
include h


theorem symm : Rear E v w l' l r' r q' q := by
  have := h.offset h.early (Nat.le_refl _) h.shift (show r+r'=r'+r by omega)
  have z := h.deep
  have k := h.suffix.cost h.aligned (h.map h.shift) (by have := h.wide;omega) h.early
  exact ⟨h.toParted.symm,h.shift.symm,by have := h.early;have := h.shift;omega,
    by have := h.warm;omega,
    by simp only [Almanac.changed,Journal.cost] at z ⊢;omega,(h.attend h.early h.shift).mp h.visit⟩

theorem endPart : Parted F w v l l' q q' :=
  h.tighten h.early h.shift h.visit

theorem contained (a : q≤i) (near : block (F.changed w) i≤block (F.changed w) j+E.radius) :
    r<j := by
  apply Nat.lt_of_not_ge
  intro bad
  have u : block (F.changed w) j≤block (F.changed w) r := (F.changed w).label_mono bad
  have v : block (F.changed w) q≤block (F.changed w) i := (F.changed w).label_mono a
  have := h.warm
  omega

theorem previous (start : q≤a.output) (e : a.Shift a' r r') (f : c.Shift c' r r')
    (old : a.Own c L (erase w)) (new : a'.Own c' L (erase v))
    (prev : F.Previous E.radius w a c) : F.Previous E.radius v a' c' := by
  intro z' k lt span
  have pos : q'≤a'.output := by have := e.output;have := h.shift;omega
  have low := h.symm.contained pos span
  obtain ⟨z,u,g⟩ := h.toParted.symm.known k (Nat.le_of_lt low)
  have l := g.output
  have high : r≤z.output := by omega
  have y := h.offset (Nat.le_trans h.early start) high e.output g.output.symm
  apply ((e.goal f old new F.length_pos).past g.symm.same.past).mp
  exact prev _ u (by have := e.output;omega) (by omega)

theorem following (start : q≤c.output) (e : a.Shift a' r r') (f : c.Shift c' r r')
    (old : a.Own c L (erase w)) (new : a'.Own c' L (erase v))
    (next : F.Following E.radius w a c) : F.Following E.radius v a' c' := by
  intro z' k lt span
  have pos : r≤c.output := Nat.le_trans h.early start
  have low : r'<z'.output := by have := f.output;omega
  obtain ⟨z,u,g⟩ := h.toParted.symm.known k (Nat.le_of_lt low)
  have l := g.output
  have high : r≤z.output := by omega
  have y := h.offset pos high f.output g.output.symm
  apply ((e.goal f old new F.length_pos).tests g.symm.same.future).mp
  exact next _ u (by have := f.output;omega) (by omega)

end Rear
end
end GSH.Mixed.Cold
