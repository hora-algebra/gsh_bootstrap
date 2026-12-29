module

public import GSH.Mixed.BoundSigns

@[expose] public section

/-!
The additional controls are phrased using actual raw low rows.
The active column determines whether a discharged arm can
ignore a hypothetical blocker. Both versions retain all the
earlier projections, irrespective of their success.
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

theorem SignalAt.archived (d : SignalAt U ((r':Int)-r) m₀ m₁) (e : m₀.present)
    (u : Replacement p) (l k : Nat) :
    archival U l u r k m₀ ↔ archival U l u r' k m₁ := by
  have x := congrArg (fun c => U.channel.table.offer (r:Int) c) (d.column e)
  simp only [Forecast.Table.offer_twice,Int.zero_add,Int.sub_add_cancel] at x
  simp only [archival,pastNeeded,x,d.slot]

def PastAt (δ : Int) :
    Option (PortRef α M V D₀ b Aux g.d) → Option (PortRef α M V D₀ b Aux g.d) → Prop
  | some x, some y => RowsAt U δ x.row y.row
  | none, none => True
  | _,_ => False

theorem PastAt.equal
    {x y : Option (PortRef α M V D₀ b Aux g.d)}
    (h : PastAt δ x y) (e : ColumnsAt U δ m₀.column m₁.column) :
    (∃ a, x=some a ∧ Beacon.Signed U a.row m₀.column) ↔
    (∃ a, y=some a ∧ Beacon.Signed U a.row m₁.column) := by
  cases x <;> cases y <;> simp only [PastAt] at h <;> first | contradiction | skip
  · simp
  simpa using same_signed h e

structure Choir (E : Ledger F)
    (w v : Journal α M (Record D₀ M V b Aux) g.d)
    (r r' : Nat) : Prop where
  valid : Almanac.permitted L w
  other : Almanac.permitted L v
  offset : ∀ i, block (F.changed w) (r+i)+block (F.changed v) r'=
    block (F.changed v) (r'+i)+block (F.changed w) r
  voice : ∀ i, SignalAt U ((r':Int)-r) (E.announce w (r+i)) (E.announce v (r'+i))
  last : ∀ i, E.closeAt w (r+i)+r'=E.closeAt v (r'+i)+r
  raw : ∀ i, PastAt ((r':Int)-r) (PortRef.normalized L (erase w) (r+i))
    (PortRef.normalized L (erase v) (r'+i))

end
end GSH.Mixed.Cold
