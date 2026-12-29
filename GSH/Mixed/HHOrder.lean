module

public import GSH.Mixed.HHNew
public import GSH.Mixed.VMargin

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

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


theorem Notice.current.record (use : Notice.current J E w u x₀ role i c₀ k o) :
    ∃ e : StoredOrder p M V, e.plan=some o.plan := by
  rcases use with ⟨_,_,_,_,d⟩|⟨_,_,_,ask⟩
  · obtain ⟨f,_,z⟩ := Option.bind_eq_some_iff.mp d
    exact ⟨.inl f,by rw [StoredOrder.plan,z];rfl⟩
  rw [Dispatching.all] at ask
  split at ask
  · obtain ⟨_,_,a,_,e⟩ := Almanac.h_valid.mp ask
    rw [highResult] at e
    split at e
    · cases e
      exact ⟨.inr (.inl ⟨_,_⟩),rfl⟩
    contradiction
  obtain ⟨a,c,u,rfl⟩ := Dispatching.low_valid ask
  rw [J.low_own u] at ask
  split at ask
  · contradiction
  split at ask
  · simp only [Almanac.askV,billV] at ask
    split at ask
    · cases ask
      exact ⟨.inr (.inr _),rfl⟩
    contradiction
  rw [Almanac.askU] at ask
  split at ask
  · obtain ⟨z,_,s⟩ := Option.bind_eq_some_iff.mp ask
    obtain ⟨a,_,e⟩ := Option.bind_eq_some_iff.mp s
    split at e
    · cases e
      exact ⟨.inr (.inl ⟨_,_⟩),rfl⟩
    contradiction
  contradiction

/-- Decoded content of an earlier order, with its actual
last comparison point made explicit. -/
structure StoredClaim (J : Dispatching F) (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (q x₀ : Nat) (u : Start p M V) (e : EarlierOrder p M V)
    (i c₀ k : Nat) (o : Ticket p M V) : Prop where
  past : x₀≤i
  early : i≤k
  issued : Notice.current J E w u x₀ e.role i c₀ k o
  span : i≤c₀
  time : c₀<q ∨ c₀=q ∧ e.role=.old
  before : k≤q
  origin : Queue.window F w q i (Notice.sender E w u e.role i) e
  finish : block (F.changed w) c₀+e.finish.val=block (F.changed w) q
  counting : Queue.counting F w q k o e
  passed : e.role=.slot → E.pilot.Qualified E.radius w i
  clear : Notice.quiet E w x₀ e.role i
  seen : Queue.signed E w q c₀ e
end
end GSH.Mixed.Cold
