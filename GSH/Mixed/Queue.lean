module

public import GSH.Mixed.Forecasts

@[expose] public section

/-!
Chapter 25, pending orders. The five observations of an
earlier candidate consist of its data at issuance, its
ordinary comparisons before issuance, the ordinary signs
through the current cut, the prior weak challenges (as a
function of the answer table for the unseen suffix), and its
numerical action through the cut.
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {d₂ e : EarlierOrder p M V}
    {θ : StoredOrder p M V}
namespace Queue


abbrev startMessage (u : Start p M V) (r : Nat) := Message.old (u.held r)

def kind (m : Message p) : Control.Role := if m.isSlot then .slot else .visit

/-- Offset from the observation cut to a stored comparison. -/
def window (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d) (q i : Nat)
    (m : Message p) (d : EarlierOrder p M V) :=
  m.present ∧ block (F.changed w) i+d.start.val=block (F.changed w) q ∧
    m.life=d.life.val ∧ (Archive.localField q m.row).row=d.sender

/-- The two crossed pairs are masked only inside the short band. -/
def crossed (role : Control.Role) (slot : Prop) : Prop :=
  (role=.visit ∧ slot) ∨ (role=.slot ∧ ¬slot)

def expects (U : Beacon.Tables p) (A : FrameTimes) (q : Nat)
    (d : EarlierOrder p M V) (m : Message p) (n : Nat) :=
  m.present → ¬ (crossed d.role m.isSlot ∧ d.finish.val≤A.near+n) →
    d.finish.val≤d.life.val+n ∧
      U.channel.table.signed d.sender.reveal (U.channel.table.offer q m.column)

def signed (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (q j : Nat) (d : EarlierOrder p M V) :=
  ∀ i, (j<i ∨ j=i ∧ d.role=.old) → i<q → expects U E.times q d (E.announce w i)
    (block (F.changed w) q-block (F.changed w) i)

def veto (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r q : Nat) (σ : Echo U) (d : EarlierOrder p M V) :=
  d.role=.visit ∧ ∃ a c : PortRef α M V D₀ b Aux g.d,
    r≤a.output ∧ EchoTable.Early E w q a c σ ∧
    block (F.changed w) a.output+d.start.val≤block (F.changed w) q+E.times.near ∧
    block (F.changed w) q≤block (F.changed w) c.output+(E.times.near+d.start.val)

def opening (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r q i : Nat) (u : Start p M V) (σ : Echo U) (d : EarlierOrder p M V) :=
  i<q ∧ kind (E.announce w i)=d.role ∧
    window F w q i (E.announce w i) d ∧
    Archive.allows E u.past w r i (E.announce w i) ∧
    ((E.announce w i).isSlot → ∃ a c : PortRef α M V D₀ b Aux g.d,
      a.output=i ∧ EchoTable.Early E w q a c σ) ∧
    block (F.changed w) (E.closeAt w i)+d.finish.val=block (F.changed w) q ∧
    signed E w q (E.closeAt w i) d

def incoming (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r q : Nat) (u : Start p M V) (d : EarlierOrder p M V) :=
  d.role=.old ∧ window F w q r (startMessage u r) d ∧
    d.start=d.finish ∧ signed E w q r d

def counting (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (q k : Nat) (o : Ticket p M V) (d : EarlierOrder p M V) :=
  Attend (F.changed w) k ∧
    block (F.changed w) k+d.age.val=block (F.changed w) q ∧
    d.terms.plan=some o.plan ∧
    d.debt=fun g => o.price (T.mul (prod T (between (erase w) k q)) g)

def trial (J : Dispatching F) (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r q i k : Nat) (u : Start p M V) (σ : Echo U)
    (d : EarlierOrder p M V) (o : Ticket p M V) :=
  r≤i ∧ i≤k ∧ k≤q ∧ counting F w q k o d ∧ ¬ veto E w r q σ d ∧
    ((opening E w r q i u σ d ∧ J.all w i k=some o) ∨
      (incoming E w r q u d ∧ r=i ∧ i=k ∧ u.ticket=some o))

def table (J : Dispatching F) (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r q : Nat) (u : Start p M V) (σ : Echo U)
    (d : EarlierOrder p M V) :=
  ∃ i k o, trial J E w r q i k u σ d o

end Queue
end
end GSH.Mixed.Cold
