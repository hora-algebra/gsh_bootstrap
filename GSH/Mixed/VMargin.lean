module

public import GSH.Mixed.VFlow
public import GSH.Mixed.VInstall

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


theorem Granted.width (d : S.Granted J E t key j d₀) :
    ((S.sample J E t).notice key).life≤capacity p := by
  cases key with
  | zero =>
    have z : (Queue.startMessage S.start S.first).life≤capacity p := by
      unfold Queue.startMessage Start.held
      cases S.start.owner with
      | none => exact Nat.zero_le _
      | some r =>
        cases k : designated S.start.past with
        | none => exact Nat.zero_le _
        | some pair =>
          obtain ⟨row,m⟩ := pair
          obtain ⟨_,_,_,_,_,z⟩ := designated_active k
          exact Nat.le_of_add_right_le (Nat.le_of_eq z)
    exact z
  | succ k =>
    rw [Archive.query (Archive.heard d.signal)]
    let l := S.position t k
    have z : (E.announce (S.script t) l).present := by
      have y := d.signal
      rw [Archive.query (Archive.heard d.signal)] at y
      exact y
    by_cases slot : (E.announce (S.script t) l).isSlot
    · obtain ⟨_,_,c⟩ := E.slot.mp slot
      obtain ⟨a,_,u,pos,_⟩ := PortRef.Owned.spots c
      change (E.announce (S.script t) l).life≤_
      rw [←pos,(E.low_at d.valid u).1]
      exact Nat.le_refl _
    have active : Attend (F.changed (S.script t)) l :=
      Classical.byContradiction fun bad => by rw [E.quiet slot bad] at z;exact z
    change (E.announce (S.script t) l).life≤_
    rw [E.high_at d.valid active];exact Nat.le_refl _

theorem Granted.span22 (d : S.Granted J E t key j d₀) :
    (S.sample J E t).clock ((S.sample J E t).notice key).last ≤
      (S.sample J E t).clock key+22 := by
  by_cases slot : ((S.sample J E t).notice key).isSlot
  · cases key with
    | zero => exact ((S.sample J E t).installed slot).elim
    | succ k =>
      have cut := Archive.heard d.signal
      have u := Speaker.fresh (E:=E) (S:=S) cut
      rw [u.ended J d.valid,u.placed J d.valid]
      rw [Archive.query cut] at slot
      obtain ⟨_,_,c⟩ := E.slot.mp slot
      obtain ⟨a,c,k,e,_⟩ := PortRef.Owned.spots c
      have old : S.first≤a.output := e.symm ▸ (bounds S.past t _).1
      rw [←e,(E.low_at d.valid k).2]
      exact k.span F d.valid (Pending.clear _ _) old
  rw [(S.sample J E t).plain _ slot]
  exact Nat.le_add_right ..


end Dossier
end
end GSH.Mixed.Cold

