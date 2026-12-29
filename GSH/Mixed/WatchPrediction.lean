module

public import GSH.Mixed.WatchChecks

@[expose] public section

/-! The cutoff compares every actual challenge without consulting
the putative target itself. -/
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {Θ η cut₀ key key₁ x₀ y₀ i₀ rank length₀ : Nat}
namespace Dossier

namespace Speaker
variable (k₀ : Speaker E S t key role i j)
include k₀


theorem predicted (J : Dispatching F) (ok : Almanac.permitted L (S.script t))
    (sure : Notice.enduring E (S.script t) (Notice.sender E (S.script t) S.start role i)
      role j cut₀) :
    let B := S.sample J E t
    ∀ m, (B.notice m).present → (B.notice key).last<m → B.clock m<cut₀ →
      ¬B.Hidden E.times key m → ¬B.expires key m ∧ B.sign U key m := by
  intro B m offer later old eligible
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ later)
  | succ m =>
    have gap := Archive.heard offer
    have life : (B.notice key).life=(Notice.sender E (S.script t) S.start role i).life := by
      unfold B; rw [k₀.exact];rfl
    have row : (B.notice key).row=(Notice.sender E (S.script t) S.start role i).row := by
      unfold B; rw [k₀.exact];rfl
    have col : (B.notice (m+1)).column=(E.announce (S.script t) (S.position t m)).column := by
      unfold B; rw [Archive.query gap];rfl
    have x := (k₀.ahead J gap).mp later
    rw [Booklet.expires,Booklet.sign,life,row,col]
    unfold B at offer old eligible ⊢
    rw [Archive.query gap] at offer
    simp only [Booklet.Hidden,k₀.role_eq,future_fresh gap,visit_kind,slot_kind,
      k₀.ended J ok,Archive.time ok,Nat.not_lt] at old eligible ⊢
    exact sure (S.position t m) x old offer eligible

end Speaker

end Dossier
end
end GSH.Mixed.Cold

