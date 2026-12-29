module

public import GSH.Mixed.QueuePrefix

@[expose] public section

/-!
A nonterminal payment can be expressed in retained-letter
coordinates. This version of the test has an explicit initial
row, closing position and counting site. A challenge with a
low orientation only uses the provisional opening column
when the tested row has already closed.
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}


namespace Notice

/-- The omission for a final default visit on a shortening. -/
def excused (g : Bool) (u v : Nat) (m : Message p) :=
  ¬m.isSlot ∧ g ∧ u=v

def first (role : Control.Role) (c j : Nat) := c<j ∨ c=j ∧ role=.old

def sender (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V)
    (role : Control.Role) (i : Nat) :=
  if role=.old then Queue.startMessage u i else E.announce w i

def current (J : Dispatching F) (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V)
    (r : Nat) (role : Control.Role) (i c k : Nat) (o : Ticket p M V) :=
  (role=.old ∧ r=i ∧ i=c ∧ i=k ∧ u.ticket=some o) ∨
  (Queue.kind (E.announce w i)=role ∧ E.closeAt w i=c ∧
    Archive.allows E u.past w r i (E.announce w i) ∧ J.all w i k=some o)

def forward (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (m : Message p) (role : Control.Role) (c h : Nat) (g : Bool) :=
  ∀ j, first role c j → j<h → (E.announce w j).present →
    ¬ (Queue.crossed role (E.announce w j).isSlot ∧
      block (F.changed w) j≤block (F.changed w) c+E.times.near) →
    ¬ excused g (block (F.changed w) h) (block (F.changed w) j) (E.announce w j) →
      block (F.changed w) j≤block (F.changed w) c+m.life ∧
        Beacon.Signed U m.row (E.announce w j).column

def quiet (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r : Nat) (role : Control.Role) (i : Nat) :=
  role=.visit → ∀ a c : PortRef α M V D₀ b Aux g.d,
    r≤a.output → a.Own c L (erase w) →
    block (F.changed w) a.output≤block (F.changed w) i+E.times.near →
    block (F.changed w) i≤block (F.changed w) c.output+E.times.near →
    ¬E.pilot.Qualified E.radius w a.output

end Notice

structure Hearing (J : Dispatching F) (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V)
    (r : Nat) (role : Control.Role) (i c k h : Nat) (o : Ticket p M V) : Prop where
  ok : Almanac.permitted L w
  past : r≤i
  issue : Notice.current J E w u r role i c k o
  source : (Notice.sender E w u role i).present
  early : i≤k
  span : i≤c
  timely : c<h
  regular : o.plan.valid
  seat : Attend (F.changed w) k
  target : o.plan.aim.Moves (F.changed w) s.δ k h
  waited : role=.old ∨ block (F.changed w) i+(E.times.near+E.times.delay)≤block (F.changed w) h
  mature : role=.visit → block (F.changed w) i+E.times.mature≤block (F.changed w) h
  passed : role=.slot → E.pilot.Qualified E.radius w i
  clear : Notice.quiet E w r role i
  prediction : Notice.forward E w (Notice.sender E w u role i) role c h o.plan.aim.general

end
end GSH.Mixed.Cold
