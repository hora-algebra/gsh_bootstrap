module

public import GSH.Mixed.SpeakerWeak

@[expose] public section

/-! Passage of the ordinary forward vote to letter coordinates,
including the exempted high in the final comparison block. -/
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

variable {h i₀ key y₀ p₀ : Nat}
namespace Dossier


theorem future_fresh (gap : FirstGap t k) (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d) :
    (S.sample J E t).kind (k+1)=Queue.kind (E.announce (S.script t) (S.position t k)) :=
  Speaker.role_eq (.fresh gap) J

theorem visit_kind (m : Message p) : Queue.kind m=.visit ↔ ¬m.isSlot := by
  unfold Queue.kind
  split <;> simp_all

theorem slot_kind (m : Message p) : Queue.kind m=.slot ↔ m.isSlot := by
  unfold Queue.kind
  split <;> simp_all

namespace Speaker
variable (k₀ : Speaker E S t key role i j)
include k₀


theorem compare_at (ok : Almanac.permitted L (S.script t)) (gap : FirstGap t k)
    (z : J.applyFor E S.past S.start t key h d₀)
    (plain : d₀.plan.mode≠Pay.Mode.terminalV) (last : FirstGap t h) :
    let m := E.announce (S.script t) (S.position t k)
    let a := Notice.sender E (S.script t) S.start role i
    let b := block (F.changed (S.script t))
    (S.sample J E t).FutureRefusal E.times U key (k+1) ↔
      Notice.first role j (S.position t k) ∧ S.position t k<S.position t h ∧
      ¬(Queue.crossed role m.isSlot ∧ b (S.position t k)≤b j+E.times.near) ∧
      ¬Notice.excused d₀.plan.aim.general (b (S.position t h)) (b (S.position t k)) m ∧
      ¬(b (S.position t k)≤b j+a.life ∧ Beacon.Signed U a.row m.column) := by
  dsimp only
  have call := Dispatching.charge (A:=Capsule.still _) z
  change (S.sample J E t).request key=_ at call
  have life : ((S.sample J E t).notice key).life=
      (Notice.sender E (S.script t) S.start role i).life := by rw [k₀.exact];rfl
  have row : ((S.sample J E t).notice key).row=
      (Notice.sender E (S.script t) S.start role i).row := by rw [k₀.exact];rfl

  have col : ((S.sample J E t).notice (k+1)).column=
      (E.announce (S.script t) (S.position t k)).column := by rw [Archive.query gap];rfl
  have lt : k+1≤h ↔ S.position t k<S.position t h :=
    ⟨point_strict _ last,fun d => Nat.lt_of_not_ge (fun f => Nat.not_le_of_gt d
      (point_order _ _ f))⟩
  simp only [Booklet.FutureRefusal,Booklet.Hidden,Booklet.exempt,Booklet.expires,
    Booklet.sign,Queue.crossed,Notice.excused,call,Shots.report,plain,decide_false,(show (false=true) ↔ False by simp),
    false_or,k₀.ahead J gap,lt,k₀.role_eq,future_fresh gap,visit_kind,slot_kind,
    k₀.ended J ok,Archive.time ok,row,col,life,Nat.not_lt]

end Speaker

end Dossier
end
end GSH.Mixed.Cold

