module

public import GSH.Mixed.HHElapsed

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


namespace Dossier

theorem uncut_age (ok : Almanac.permitted L (S.script t)) (size : m<p.L.d) :
    S.uncut F t j m =
      if m<elapsed (F.changed (S.script t)) S.first (S.position t j) then
        F.newer (S.script t) (S.position t j) m
      else S.table (m-elapsed (F.changed (S.script t)) S.first (S.position t j)) := by
  unfold uncut Pay.Tape.advance span capElapsed
  rw [ite_eq_left ok]
  split
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]
    congr 1
    omega

theorem uncut_advance (ok : Almanac.permitted L (S.script t))
    (seat : Attend (F.changed (S.script t)) (S.position t i))
    (lt : S.position t i<S.position t j)
    (size : m<p.L.d) :
    S.uncut F t j m =
      if m<elapsed (F.changed (S.script t)) (S.position t i) (S.position t j) then
        F.newer (S.script t) (S.position t j) m
      else S.uncut F t i (m-elapsed (F.changed (S.script t)) (S.position t i) (S.position t j)) := by
  have low : S.first≤S.position t i := (bounds _ _ _).1
  rw [uncut_age ok size,elapsed_at seat low (Nat.le_of_lt lt)]
  by_cases u : m<elapsed (F.changed (S.script t)) (S.position t i) (S.position t j)
  · rw [ite_eq_left u,ite_eq_left (by omega)]
  rw [ite_eq_right u,uncut_age ok (by omega),Almanac.redirect ok seat lt (Nat.le_of_not_gt u) size]
  split
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]
    congr 1
    omega

theorem uncut_base (seat : Attend (F.changed (S.script t)) S.first) :
    S.uncut F t 0=S.table := by
  have first₀ : S.position t 0=S.first := by
    simp [position,point,first,gap,headAt]
    rfl
  have p : S.span F t 0=0 := by
    simp [span,capElapsed,first₀,elapsed,seat]
  funext m
  simp [uncut,Pay.Tape.advance,p]

end Dossier
end
end GSH.Mixed.Cold
