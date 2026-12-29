module

public import GSH.Mixed.HHCache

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


theorem Transport.decode (h : EqAt U δ i i')
    (a : ∀ ⦃a v⦄, C₀ a=some v → v.target=Content.target v.raw)
    (b : ∀ ⦃a v⦄, C₁ a=some v → v.target=Content.target v.raw)
    (e : Register.capture p.L (tape (-(i:Int)) C₀)=
      Register.capture p.L (tape (-(i':Int)) C₁)) :
    Pay.Tape.Shared p.L.d C₁ (tape δ C₀) := by
  intro m size
  have z := congrFun e ⟨m,size⟩
  simp only [Register.capture,tape] at z ⊢
  cases k : C₀ m with
  | none =>
    cases l : C₁ m with
    | none => rfl
    | some y => rw [k,l] at z; contradiction
  | some x =>
    cases l : C₁ m with
    | none => rw [k,l] at z; contradiction
    | some y =>
      rw [k,l] at z
      have u : entry (-(i:Int)) x.raw=entry (-(i':Int)) y.raw := Option.some.inj z
      have k₀ : x=Register.emit Content.target x.raw := by
        have := a k
        cases x
        exact congrArg (fun val => Pay.Packet.mk val _) this
      have k₁ : y=Register.emit Content.target y.raw := by
        have := b l
        cases y
        exact congrArg (fun val => Pay.Packet.mk val _) this
      rw [Option.map_some,k₀,k₁,issued,restore h u]

theorem Dossier.uncut_entries (S : RegisterState α M V D₀ b Aux g.d)
    (F : Almanac T R s C L (Record D₀ M V b Aux))
    (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    ∀ ⦃a v⦄, S.uncut F t i a=some v → v.target=Content.target v.raw := by
  intro a v k
  unfold uncut Pay.Tape.advance at k
  split at k <;> exact (Register.writes _ _ k).1

end
end GSH.Mixed.Cold
