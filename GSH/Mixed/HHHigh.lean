module

public import GSH.Mixed.HHPoint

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


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem high (ok : Equipped J E) (e : PairAt q q' j j' i i')
    (a₀ : Attend (F.changed w) i) :
    StableHigh J E (erase w) (erase v) i i' j j' := by
  rcases e with ⟨rfl,rfl⟩|⟨lt,_,pos⟩
  · exact h.first
  have step := h.horizon.old.here.separated a₀ lt
  rcases Nat.lt_or_ge i r with before|after
  · exact h.following i i' step before pos a₀
  have V₀ := h.horizon.part
  have := V₀.wide
  have := V₀.aligned
  have := h.horizon.align
  have a : i+l'=i'+l := by omega
  have b := ok.stable V₀.suffix a (by omega)
  have m := V₀.suffix.next a (by omega)
  have x : l<i := by have := (F.measured _ V₀.ok).pos;omega
  have y := (F.line (erase w)).next_adv i
  refine ⟨⟨?_,b.signal,b.amount,by omega,by have := b.first;omega,b.both⟩,?_⟩
  · exact congrArg (prod T) (V₀.suffix.segment a m x (by omega))
  rw [show (j':Int)-j=l'-l by omega]
  exact b.signs

theorem highSignal (ok : Equipped J E) (e : PairAt q q' j j' i i')
    (a₀ : Attend (F.changed w) i) :
    SignalAt U ((j':Int)-j) (E.announce w i) (E.announce v i') := by
  have u := (h.high ok e a₀).signs
  rw [E.high_at h.horizon.old.ok a₀,E.high_at h.horizon.new.ok (h.attend e a₀)]
  exact ⟨⟨Iff.rfl,Iff.rfl,rfl,Iff.rfl,fun _ => u.1⟩,fun _ => u.2⟩

theorem highLate (e : PairAt q q' j j' i i') (a₀ : Attend (F.changed w) i)
    (y : F.okHigh J.S J.B (erase w) i) : j+s.δ+200*s.R≤F.firstAt J.S J.B (erase w) i := by
  rcases e with ⟨rfl,rfl⟩|⟨lt,_⟩
  · exact h.anchor y
  exact Nat.le_trans h.distant
    (Nat.le_trans (h.horizon.old.here.separated a₀ lt) (F.first_bounds _ _ y).1)

theorem highCall (ok : Equipped J E) (e : PairAt q q' j j' i i')
    (a₀ : Attend (F.changed w) i) (align : k+j'=k'+j) :
    J.all w i k=J.all v i' k' := by
  have z := h.high ok e a₀
  have d := z.rank h.suffix align (h.highLate e a₀)
  have y := h.attend e a₀
  rw [J.high_visit h.horizon.old.ok a₀,J.high_visit h.horizon.new.ok y]
  have stop : (F.line (erase w)).bound+j'=(F.line (erase v)).bound+j := h.suffix.shield.stop
  have := z.high.time
  have g (v₀ : Rank p) : highResult (F.steady J.S J.B (erase w) i) v₀=
      highResult (F.steady J.S J.B (erase v) i') v₀ := by
    unfold highResult highTicket
    rw [z.high.signal,z.high.amount]
  simp only [Almanac.askHigh,a₀,y,d,funext g,h.horizon.old.ok,h.horizon.new.ok,
    show (k<(F.line (erase w)).bound) ↔ (k'<(F.line (erase v)).bound) by omega,
    show ((F.line (erase w)).next i=k) ↔ ((F.line (erase v)).next i'=k') by omega]

end HHSeam
end
end GSH.Mixed.Cold
