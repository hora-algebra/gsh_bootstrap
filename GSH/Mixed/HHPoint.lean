module

public import GSH.Mixed.HHRank

@[expose] public section

/-!
After a high agreement the current visits need not have the
same displacement as the physical cuts. Every later active
position, including openings before the next visit, uses the
literal displacement of the cuts.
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

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}


def PairAt (q q' j j' i i' : Nat) :=
  (i=q ∧ i'=q') ∨ (q<i ∧ q'<i' ∧ i+j'=i'+j)

namespace PairAt
variable (e : PairAt q q' j j' i i')
include e
theorem left : q≤i := by rcases e with f|f <;> omega
theorem right : q'≤i' := by rcases e with f|f <;> omega
theorem symm : PairAt q' q j' j i' i := by
  rcases e with a|a
  · exact .inl ⟨a.2,a.1⟩
  exact .inr ⟨a.2.1,a.1,a.2.2.symm⟩
theorem later (g : q<i) : q'<i' ∧ i+j'=i'+j :=
  (e.resolve_left fun r => Nat.ne_of_lt g r.1.symm).2
theorem lt (a : PairAt q q' j j' k k') : i<k ↔ i'<k' := by
  rcases e with t|t <;> rcases a with u|u <;> omega
theorem le (a : PairAt q q' j j' k k') : i≤k ↔ i'≤k' := by
  have := a.lt e
  omega
theorem unique (a : PairAt q q' j j' i k') : i'=k' := by
  have := e.le a
  have := a.le e
  omega
end PairAt

theorem Attend.separated {P : Line} (a : Attend P q) (b : Attend P i) (p₀ : q<i) :
    P.next q≤i := by
  obtain ⟨_,m,rfl⟩ := Orbit.suffix a b (Nat.le_of_lt p₀)
  cases m with
  | zero => exact False.elim ((Nat.lt_irrefl _) p₀)
  | succ m => exact P.chart.order_time (show 1≤m+1 by omega) q


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem blocks (a : PairAt q q' j j' i i') :
    block (F.changed w) i+block (F.changed v) q'=
    block (F.changed v) i'+block (F.changed w) q := by
  rcases a with ⟨rfl,rfl⟩|⟨x,y,d⟩
  · exact Nat.add_comm ..
  exact h.horizon.offset x y d

theorem phase (a : PairAt q q' j j' i i') : EqAt U ((j':Int)-j) i i' := by
  rcases a with ⟨rfl,rfl⟩|⟨_,_,d⟩
  · exact h.horizon.phase
  unfold EqAt
  rw [show (i':Int)-(j'-j)=i by omega]

theorem attend (a : PairAt q q' j j' i i') (u : Attend (F.changed w) i) :
    Attend (F.changed v) i' := by
  rcases a with ⟨rfl,rfl⟩|⟨x,_,d⟩
  · exact h.horizon.new.here
  exact h.horizon.roads.move (h.horizon.old.here.separated u x)
    (by have := h.horizon.root;omega) u

theorem step (u : (F.changed w).next q≤i) (d : i+j'=i'+j) :
    PairAt q q' j j' i i' := by
  have := h.horizon.root
  have := (F.changed w).next_adv q
  have := (F.changed v).next_adv q'
  exact .inr ⟨by omega,by omega,d⟩

theorem visit (u : Attend (F.changed w) i) (lo : q≤i) :
    ∃ i', PairAt q q' j j' i i' := by
  rcases Nat.eq_or_lt_of_le lo with rfl|lt
  · exact ⟨q',.inl ⟨rfl,rfl⟩⟩
  have e := h.horizon.old.here.separated u lt
  have := h.horizon.root
  exact ⟨(F.changed v).next q'+(i-(F.changed w).next q),h.step e (by omega)⟩

theorem last : PairAt q q' j j' r r' := h.step h.horizon.later h.horizon.align

theorem finish : PairAt q q' j j' (headAt w) (headAt v) := by
  have := h.horizon.align
  have := h.horizon.part.size
  have x : r≤headAt w := by
    have := Dispatching.bound F w h.horizon.old.ok
    have := h.horizon.part.prior.1
    omega
  exact h.step (Nat.le_trans h.horizon.later x) (by omega)


end HHSeam
end
end GSH.Mixed.Cold
