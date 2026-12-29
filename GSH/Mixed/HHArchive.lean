module

public import GSH.Mixed.HHEcho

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


theorem _root_.GSH.Incidence.RowsAt.reverse {a c : Beacon.Past p}
    (f : RowsAt U ((j':Int)-j) a c) : RowsAt U ((j:Int)-j') c a := by
  have z := congrArg (U.channel.table.store ((j:Int)-j')) f
  simp only [Forecast.Table.store_twice,Int.zero_add,show (j':Int)-j+((j:Int)-j')=0 by omega] at z
  exact z.symm

/-- At the original agreement, compare the archives as projected
at the held gap. On later orbit resumptions compare the entire
installed past record at corresponding starting points. -/
def SharedPast (E : Ledger F)
    (w v : Journal α M (Record D₀ M V b Aux) g.d)
    (q q' j j' x₀ x₁ : Nat) (u u' : Start p M V) :=
  (x₀≤q ∧ x₁≤q' ∧ Archive.projection E w u.past x₀ q=Archive.projection E v u'.past x₁ q') ∨
  (q<x₀ ∧ PairAt q q' j j' x₀ x₁ ∧ u=u')


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem looks (ok : Equipped J E) (low : q≤k) {d : Beacon.Past p}
    (seen : Archive.looks E w k d) :
    ∃ k' d', PairAt q q' j j' k k' ∧ Archive.looks E v k' d' ∧
      RowsAt U ((j':Int)-j) d d' := by
  rcases seen with ⟨att,rfl⟩|⟨a,z,rfl,rfl⟩
  · obtain ⟨i',e⟩ := h.visit att low
    exact ⟨i',_,e,.inl ⟨h.attend e att,rfl⟩,(h.high ok e att).signs.1⟩
  obtain ⟨a',n,m,p⟩ := h.horizon.translate z low
  exact ⟨a'.output,_,.inr ⟨h.horizon.strict z low,p,m.output⟩,.inr ⟨a',n,rfl,rfl⟩,
    m.norm_row⟩

theorem avoid (ok : Equipped J E) (e : PairAt q q' j j' i i')
    (yes : (E.announce w i).present) (gap : PairAt q q' j j' k k')
    (test : Archive.avoid E w i k (E.announce w i)) :
    Archive.avoid E v i' k' (E.announce v i') := by
  intro d' next short mode
  obtain ⟨x,d,g,look,z⟩ := h.symm.looks ok gap.right next
  obtain rfl : x=k := g.unique gap.symm
  have u := z.reverse
  have z₀ := (h.disclose ok e yes).2
  have knd : d.kind.kind=d'.kind.kind := congrArg Forecast.Row.kind u
  have a : slotRole d.kind ↔ slotRole d'.kind := by
    revert knd
    cases d.kind <;> cases d'.kind <;> simp [Finish.kind,slotRole]
  have y := h.blocks e
  have f := h.blocks gap
  rw [←same_signed u (z₀.column yes)]
  exact test d look (by omega) (mode.imp (fun o => by rwa [a,z₀.slot]) (by omega))


end HHSeam
end
end GSH.Mixed.Cold
