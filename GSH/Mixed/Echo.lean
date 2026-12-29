module

public import GSH.Mixed.Extended

@[expose] public section

/-!
For weak conditions we use the complete Boolean table on the
finite set of tests. Translation acts on the names of tests, not
on a choice of witnesses for the table.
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

namespace EchoTable

def before (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d) (i : Nat) : Echo U :=
  fun k => U.west i fun e => ∃ z : PortRef α M V D₀ b Aux g.d,
    z.Known L (erase w) ∧ z.output<i ∧ block (F.changed w) i≤block (F.changed w) z.output+k.val ∧
    z.back=e

def after (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d) (i : Nat) : Echo U :=
  fun k => U.east i fun e => ∃ z : PortRef α M V D₀ b Aux g.d,
    z.Known L (erase w) ∧ i≤z.output ∧ block (F.changed w) z.output≤block (F.changed w) i+k.val ∧
    z.ahead=e

theorem read_before (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (i : Nat) (k : Tick p) (goal : Beacon.Target p) :
    before F w i k (U.name i goal) ↔
    ∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (erase w) → z.output<i →
      block (F.changed w) i≤block (F.changed w) z.output+k.val → U.past goal z.back := by
  constructor
  · exact fun h z kn lt near => h goal rfl z.back ⟨z,kn,lt,near,rfl⟩
  rintro h t eq _ ⟨z,kn,lt,near,rfl⟩
  exact (U.same eq _ (.single 0)).1.mpr (h z kn lt near)

theorem read_after (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (i : Nat) (k : Tick p) (goal : Beacon.Target p) :
    after F w i k (U.name i goal) ↔
    ∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (erase w) → i≤z.output →
      block (F.changed w) z.output≤block (F.changed w) i+k.val → U.tests goal z.ahead := by
  constructor
  · exact fun h z kn lt near => h goal rfl z.ahead ⟨z,kn,lt,near,rfl⟩
  rintro h t eq _ ⟨z,kn,lt,near,rfl⟩
  exact (U.same eq (.single 0) _).2.mpr (h z kn lt near)

theorem matched (U : Beacon.Tables p) (δ : Int) (t : Beacon.Target p) :
    ∃ t', ItemAt U δ t t' := by
  cases t with
  | first l u z => exact ⟨_,.first (.move U δ l) (.move U δ z) u⟩
  | last r v Z h => exact ⟨_,.last (.move U δ r) (.move U δ h) v Z⟩
  | pair l r u v Z => exact ⟨_,.pair (.move U δ l) (.move U δ r) u v Z⟩

theorem extend_after (same : EqAt U δ i i')
    (h : ∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (erase w) → i≤z.output →
      ∃ z' : PortRef α M V D₀ b Aux g.d, z'.Known L (erase v) ∧ i'≤z'.output ∧
       block (F.changed v) z'.output+block (F.changed w) i =
         block (F.changed w) z.output+block (F.changed v) i' ∧ EAt U δ z.ahead z'.ahead)
    (k : Tick p) (x : U.Index) (good : after F v i' k x) :
    after F w i k x := by
  rintro goal rfl _ ⟨z,kn,lt,near,rfl⟩
  obtain ⟨t,hr⟩ := matched U δ goal
  obtain ⟨z',kn',lt',eq,sign⟩ := h z kn lt
  exact (hr.tests sign).mpr (good t (hr.name same).symm _ ⟨z',kn',lt',by omega,rfl⟩)

theorem extend_before (same : EqAt U δ i i')
    (h : ∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (erase w) → z.output<i →
      ∃ z' : PortRef α M V D₀ b Aux g.d, z'.Known L (erase v) ∧ z'.output<i' ∧
       block (F.changed v) z'.output+block (F.changed w) i =
         block (F.changed w) z.output+block (F.changed v) i' ∧ WAt U δ z.back z'.back)
    (k : Tick p) (x : U.Index) (good : before F v i' k x) :
    before F w i k x := by
  rintro goal rfl _ ⟨z,kn,lt,near,rfl⟩
  obtain ⟨t,hr⟩ := matched U δ goal
  obtain ⟨z',kn',lt',eq,sign⟩ := h z kn lt
  exact (hr.past sign).mpr (good t (hr.name same).symm _ ⟨z',kn',lt',by omega,rfl⟩)

end EchoTable

end
end GSH.Mixed.Cold
