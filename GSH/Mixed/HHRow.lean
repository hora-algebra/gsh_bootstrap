module

public import GSH.Mixed.HHRecall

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



namespace StoredClaim
variable (claim : StoredClaim J E w q x₀ u e₀ i c₀ k o)
include claim

theorem toLater (start : q≤j) : Notice.first e₀.role c₀ j := by
  rcases claim.time with y|⟨z,d⟩
  · exact .inl (by omega)
  rcases Nat.eq_or_lt_of_le start with v|v
  · exact .inr ⟨z.trans v,d⟩
  exact .inl (by omega)

theorem start : i≤q := Nat.le_trans claim.early claim.before

theorem recorded (now : Frontier E w q) :
    Queue.table J E w x₀ q u (EchoTable.after F w q) e₀ :=
  ⟨_,_,_,claim.pack now⟩
end StoredClaim


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
  (claim : StoredClaim J E w q x₀ u e₀ i c₀ k o)
  (other : StoredClaim J E v q' x₁ u' e₀ i' c₁ k' o')
include h claim other

theorem prior_sign (a : SignalAt U ((j':Int)-j) m₀ m₁) (live : m₀.present) :
    Beacon.Signed U (Notice.sender E w u e₀.role i).row m₀.column ↔
      Beacon.Signed U (Notice.sender E v u' e₀.role i').row m₁.column := by
  have la := claim.origin.2.2.2
  have lb := other.origin.2.2.2
  rw [←Archive.fresh (y:=q),←Archive.fresh (y:=q'),la,lb,
    Archive.move_offer h.horizon.phase (a.column live)]

omit h in
theorem equalPlan :
    o.plan=o'.plan :=
  Option.some.inj (claim.counting.2.2.1.symm.trans other.counting.2.2.1)

omit h in
theorem equalDebt (g₀ : M) :
    o.price (T.mul (prod T (between (erase w) k q)) g₀)=
    o'.price (T.mul (prod T (between (erase v) k' q')) g₀) :=
  congrFun (claim.counting.2.2.2.symm.trans other.counting.2.2.2) g₀

end HHSeam
end
end GSH.Mixed.Cold
