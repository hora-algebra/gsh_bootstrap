module

public import GSH.Mixed.HHPurse
public import GSH.Mixed.HHInput
public import GSH.Mixed.VMargin
public import GSH.Mixed.VComplete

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

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index₀ : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}

variable {P : Line} {m₂ m₃ : Nat} {z₀' : Mandate p M V}
    {C₀ C₁ : Pay.Tape (Content p M V)}
    {y₀ y₁ : Content p M V}

variable {d₁ : Bid p M V} {role' : Control.Role} {i₂ k₂ : Nat}

namespace Dossier


def held (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d) := S.first+headAt x

theorem at_held (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d) : S.position (x++t) x.length=S.held x := by
  rw [position,Journal.cut]
  rfl

structure HHRun (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d) (q : Nat) : Prop where
  arrived : Arrived J E S (x++t)
  cut : Canonical x
  before : q≤S.held x
  here : Attend (F.changed (S.script (x++t))) (S.held x)
  noPay : S.Quiet J E (x++t) (x.length+1)
  safe : S.FreeWindow J E (x++t) q (p.hist+11999)
  soon : block (F.changed (S.script (x++t))) (S.held x)≤
    block (F.changed (S.script (x++t))) q + E.radius + 10000
  margin : block (F.changed (S.script (x++t))) q + E.times.terminal + 2*E.radius + 12000 <
    block (F.changed (S.script (x++t))) (headAt (S.script (x++t)))

structure HHJoint (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (x' t' : Incidence.Program α M V D₀ b Aux g.d)
    (q q' j j' l l' r r' : Nat) : Prop where
  left : HHRun J E S x t q
  right : HHRun J E S₁ x' t' q'
  seam : HHSeam J E (S.script (x++t)) (S₁.script (x'++t')) q q' j j' l l' r r'
  pair : PairAt q q' j j' (S.held x) (S₁.held x')
  record : SharedPast E (S.script (x++t)) (S₁.script (x'++t')) q q' j j'
    S.first S₁.first S.start S₁.start
  past : S.first≤q →
    Queue.table J E (S.script (x++t)) S.first q S.start=
    Queue.table J E (S₁.script (x'++t')) S₁.first q' S₁.start
  cache : Pay.Tape.Shared p.L.d (S₁.uncut F (x'++t') x'.length)
    (Transport.tape ((j':Int)-j) (S.uncut F (x++t) x.length))


end Dossier
end
end GSH.Mixed.Cold

