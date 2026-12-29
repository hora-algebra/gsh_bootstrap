module

public import GSH.Mixed.HHNear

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


theorem literal_steps (h : Pending w q) (lo : q≤r)
    (seat : Attend (F.changed w) r)
    (hi : i<(F.changed w).bound)
    (many : block (F.changed w) r+k≤block (F.changed w) i)
    (positive : 0<k) :
    (F.line (erase w)).chart.step r k≤i := by
  have le : r≤i := by
    apply Nat.le_of_not_gt
    intro bad
    have u : block (F.changed w) i≤block (F.changed w) r :=
      Line.label_mono _ (Nat.le_of_lt bad)
    omega
  have order := (F.changed w).age_gap (Classical.choose_spec seat.2) hi le
  rw [←(h.after _).orbit lo]
  apply Nat.le_trans _ order
  have gap : k≤block (F.changed w) i-block (F.changed w) r := by omega
  exact (F.changed w).chart.order_time gap _

theorem Parted.heat (h : Parted F w v l l' r r')
    (start : Pending w q) (lo : q≤r)
    (end₀ : Attend (F.changed w) i)
    (eq : i+r'=i'+r)
    (sufficient : block (F.changed w) r+E.radius+1≤block (F.changed w) i)
    (room : 22≤E.radius+1) :
    Rear E w v l l' r r' i i' := by
  let P := F.line (erase w)
  have long := literal_steps start lo h.prior end₀.1
    (show block (F.changed w) r+(E.radius+1)≤block (F.changed w) i by omega) (by omega)
  have le : r≤i := Nat.le_trans (P.chart.order_time (Nat.zero_le _) _) long
  refine ⟨h,eq,le,sufficient,?_,end₀⟩
  have durable := (F.measured _ h.ok).interval_low (show P.site r from h.prior.alive.2)
    (Nat.lt_of_le_of_lt long end₀.1)
  have cost := P.ordered s.δ long
  have : 22*s.δ≤(E.radius+1)*s.δ := Nat.mul_le_mul_right s.δ room
  simp only [Almanac.changed,Journal.cost]
  unfold P at *
  omega

end
end GSH.Mixed.Cold
