module

public import GSH.Mixed.VGuarantee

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

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}

theorem via_adequate
    (way : VPath F (S.script (y++t)) r (S.position (y++t) y.length) m)
    (good : Almanac.permitted L (S.script (y++t)))
    (past : S.first<r) (rank : name.rank=none) (limit : m<name.count.val)
    (owner : (S.advance F (y++t) y.length (relay name row f)).start.owner=some f)
    (keep : Retain f m) :
    Adequate F (S.advance F (y++t) y.length (relay name row f)) t r := by
  intro _
  rw [via_kept rank,advance_first,way.time]
  refine ⟨way.endpoint,?_⟩
  intro k size within
  rw [retain_table owner keep within]
  exact via_table way good past rank limit size within

theorem via_observed
    (way : VPath F (S.script (y++t)) r (S.position (y++t) y.length) age.val)
    (good : Almanac.permitted L (S.script (y++t)))
    (past : S.first<r) (rank : name.rank=none) (limit : age.val<name.count.val)
    (visible : p.L.R≤age.val)
    (paid : letter.plan.goal.adjust p.L age.val=some goal)
    (written : F.readPost (erase (S.script (y++t))) r=
      some (Transport.post Δ (place,letter)))
    (roweq : row=⟨letter.forecast,place.shift (q:Int)⟩)
    (stamp : EqAt U Δ (q:Int) (S.place (y++t) y.length)) :
    (S.advance F (y++t) y.length (relay name row (Parent p age letter price))).start.owner=
      some (Parent p age letter price) := by
  apply via_low (place:=place.shift (-Δ)) rank visible paid
  · rw [Transport.shift_eq stamp,roweq]
  rw [via_table way good past rank limit age.isLt (Nat.le_refl _),
    Almanac.newer_visit good way.early way.on age.isLt,written]
  rfl


end Dossier
end
end GSH.Mixed.Cold

