module

public import GSH.Mixed.Equipped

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


theorem Road.lineRank {P Q : Line} {k δ₀ : Nat}
    (h : Road P Q r r') (u : P.Measured δ₀ k) (p₀ : Q.Measured δ₀ k)
    (start : r≤i) (endAt : r≤j)
    (e : i+r'=i'+r) (d : j+r'=j'+r) (alive : Alive P i) :
    lineRank p P δ₀ i j=lineRank p Q δ₀ i' j' := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le start
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le endAt
  rw [show i'=r'+a by omega,show j'=r'+z by omega]
  have other := (h.live a).mp alive
  apply option_eq
  intro b
  rw [lineRank_eq,lineRank_eq,Line.visible_suffix h.left,Line.visible_suffix h.right,
    Line.slot_suffix h.left u alive.2 alive.1,Line.slot_suffix h.right p₀ other.2 other.1,
    h.suffix]


namespace Parted
variable (h : Parted F w v l l' r r')
include h


theorem highRank (ok : Equipped J E)
    (start : r≤i) (endAt : r≤j) (e : i+r'=i'+r) (d : j+r'=j'+r) :
    F.hRank J.S J.B (erase w) i j=F.hRank J.S J.B (erase v) i' j' := by
  have m := ok.stable h.suffix (h.map e) (by have := h.wide;omega)
  unfold Almanac.hRank requestedRank
  rw [m.both]
  split
  · next yes =>
    have y := m.both.mpr yes
    have live := F.le_visit _ _ y
    have same := m.first
    have := h.aligned

    exact h.road.lineRank (F.measured _ h.ok) (F.measured _ h.valid)
      (Nat.le_trans start (F.first_bounds _ _ y).1) endAt (by omega) d
      ⟨live,(search _ _ _).yes live⟩
  rfl

theorem high (ok : Equipped J E)
    (start : r≤i) (endAt : r≤j) (e : i+r'=i'+r) (d : j+r'=j'+r) :
    F.askHigh J.S J.B w i j=F.askHigh J.S J.B v i' j' := by
  have m := ok.stable h.suffix (h.map e) (by have := h.wide;omega)
  have k := h.highRank ok start endAt e d
  have y := h.suffix.next (h.map e) (by have := h.wide;omega)
  have stop : (F.line (erase w)).bound+r'=(F.line (erase v)).bound+r := h.stop
  have := h.aligned
  have g (v₀ : Rank p) : highResult (F.steady J.S J.B (erase w) i) v₀=
      highResult (F.steady J.S J.B (erase v) i') v₀ := by
    unfold highResult highTicket
    rw [m.signal,m.amount]
  simp only [Almanac.askHigh,h.attend start e,k,funext g,
    h.ok,h.valid,
    show (j<(F.line (erase w)).bound) ↔ (j'<(F.line (erase v)).bound) by omega,
    show ((F.line (erase w)).next i=j) ↔ ((F.line (erase v)).next i'=j') by omega]


end Parted
end
end GSH.Mixed.Cold
