module

public import GSH.Mixed.HHConverse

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


namespace HHRun
variable (a₁ : HHRun J E S x t q)
include a₁


theorem later (d : S.Granted J E (x++t) i h₀ d₀) : x.length<h₀ :=
  Nat.lt_of_not_ge fun u => a₁.noPay d (Nat.lt_succ_of_le u)

theorem past (d : S.Granted J E (x++t) i h₀ d₀)
    (e : FirstGap (x++t) h₀) :
    S.held x<S.position (x++t) h₀ := by
  rw [←at_held S x t]
  exact Journal.point_strict S.past e (a₁.later d)

theorem after (d : S.Granted J E (x++t) i h₀ d₀)
    (e : FirstGap (x++t) h₀) :
    q<S.position (x++t) h₀ := Nat.lt_of_le_of_lt a₁.before (a₁.past d e)

theorem far (d : S.Granted J E (x++t) i h₀ d₀)
    (e : FirstGap (x++t) h₀) (general : d₀.plan.aim.general) :
    block (F.changed (S.script (x++t))) q+p.hist+12000≤
      block (F.changed (S.script (x++t))) (S.position (x++t) h₀) := by
  have start : block (F.changed (S.script (x++t))) q≤E.beat S.past (x++t) h₀ := by
    rw [beat_read E d.valid]
    exact Line.label_mono _ (Nat.le_of_lt (a₁.after d e))
  have u := a₁.safe d general start
  rw [beat_read E d.valid] at u
  apply Nat.le_of_not_gt
  intro late
  exact u (by omega)

theorem recent (d : S.Granted J E (x++t) i h₀ d₀)
    (e : FirstGap (x++t) h₀) (plain : d₀.plan.mode≠Pay.Mode.terminalV)
    (b : Speaker E S (x++t) i role k k') :
    block (F.changed (S.script (x++t))) q≤
      block (F.changed (S.script (x++t))) k+capacity p := by
  have z := d.duration plain
  rw [beat_read E d.valid,beat_read E d.valid,b.at_index] at z
  have start : block (F.changed (S.script (x++t))) q≤
    block (F.changed (S.script (x++t))) (S.position (x++t) h₀) :=
      Line.label_mono _ (Nat.le_of_lt (a₁.after d e))
  have := p.L.veryLong
  have := p.L.age
  have := p.L.window
  unfold duration at z
  unfold capacity
  omega


end HHRun

end Dossier
end
end GSH.Mixed.Cold

