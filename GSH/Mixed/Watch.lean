module

public import GSH.Mixed.MirrorWaiting

@[expose] public section

/-! The conservative test at a visit. A matching future target need
not exist on this spelling. The test only asks for preconditions,
the reference and ordinary predictions strictly before a cutoff. -/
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

variable {Θ η cut₀ key key₁ x₀ y₀ i₀ rank length₀ : Nat}

def Notice.enduring (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (m : Message p) (role : Control.Role) (c cut₀ : Nat) :=
  ∀ j, Notice.first role c j → block (F.changed w) j<cut₀ → (E.announce w j).present →
    ¬ (Queue.crossed role (E.announce w j).isSlot ∧
      block (F.changed w) j≤block (F.changed w) c+E.times.near) →
      block (F.changed w) j≤block (F.changed w) c+m.life ∧
        Beacon.Signed U m.row (E.announce w j).column

structure Watch (J : Dispatching F) (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V)
    (r q : Nat) (role : Control.Role) (i c k cut₀ : Nat) (o : Ticket p M V) : Prop where
  ok : Almanac.permitted L w
  past : r≤i
  issue : Notice.current J E w u r role i c k o
  source : (Notice.sender E w u role i).present
  early : i≤k
  anchor : k≤q
  span : i≤c
  remembered : cut₀≤block (F.changed w) q
  waited : block (F.changed w) i+(E.times.near+E.times.delay)≤block (F.changed w) q
  passed : role=.slot → E.pilot.Qualified E.radius w i
  clear : Notice.quiet E w r role i
  prediction : Notice.enduring E w (Notice.sender E w u role i) role c cut₀

theorem Hearing.survives (h : Hearing J E w u r role i j k hit o)
    (before : block (F.changed w) q≤block (F.changed w) hit)
    (remember : cut₀≤block (F.changed w) q)
    (ready : block (F.changed w) k+(E.times.near+E.times.delay)≤block (F.changed w) q) :
    Watch J E w u r q role i j k cut₀ o := by
  have low : block (F.changed w) i≤block (F.changed w) k := (F.changed w).label_mono h.early
  have := E.times.lag
  have l : k<q := SmoothSite.is_after (F:=F) (w:=w) (by omega)
  refine ⟨h.ok,h.past,h.issue,h.source,h.early,Nat.le_of_lt l,h.span,remember,
    by omega,h.passed,h.clear,?_⟩
  intro a first old shown seen
  have lt : a<hit := SmoothSite.is_after (F:=F) (w:=w) (by omega)
  apply h.prediction a first lt shown seen
  rintro ⟨_,_,e⟩;omega

end
end GSH.Mixed.Cold
