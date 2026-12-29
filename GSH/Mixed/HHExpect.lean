module

public import GSH.Mixed.HHUnpack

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


namespace Queue

theorem expectation (e : window F w q i m₀ e₀)
    (endAt : block (F.changed w) c₀+e₀.finish.val=block (F.changed w) q)
    (hi : k≤q)
    (yes : m₁.present)
    (allowed : ¬(crossed e₀.role m₁.isSlot ∧
      block (F.changed w) k≤block (F.changed w) c₀+E.times.near)) :
    expects U E.times q e₀ m₁ (block (F.changed w) q-block (F.changed w) k) ↔
      block (F.changed w) k≤block (F.changed w) c₀+m₀.life ∧
        Beacon.Signed U m₀.row m₁.column := by
  have lt : block (F.changed w) k≤block (F.changed w) q := (F.changed w).label_mono hi
  have a := e.2.2.1
  have d := e.2.2.2
  unfold expects
  rw [←d,Archive.fresh]
  constructor
  · intro x
    obtain ⟨bound,s⟩ := x yes fun z => allowed ⟨z.1,by omega⟩
    exact ⟨by omega,s⟩
  intro x _ _
  exact ⟨by have := x.1;omega,x.2⟩

theorem memory (now : Attend (F.changed w) q) (after : q≤h₀)
    (e : window F w q i m₀ e₀)
    (endAt : block (F.changed w) c₀+e₀.finish.val=block (F.changed w) q)
    {gen : Bool} (scan : Notice.forward E w m₀ e₀.role c₀ h₀ gen) :
    signed E w q c₀ e₀ := by
  intro k first low act check
  have short := Archive.before_visit now low
  have step : block (F.changed w) q≤block (F.changed w) h₀ :=
    (F.changed w).label_mono after
  have test : ¬(crossed e₀.role (E.announce w k).isSlot ∧
      block (F.changed w) k≤block (F.changed w) c₀+E.times.near) :=
    fun z => check ⟨z.1,by omega⟩
  exact (expectation e endAt (Nat.le_of_lt low) act test).mpr
    (scan k first (by omega) act test (fun z => by have := z.2.2;omega)) act check

end Queue
end
end GSH.Mixed.Cold
