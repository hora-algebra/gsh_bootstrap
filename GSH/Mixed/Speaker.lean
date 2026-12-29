module

public import GSH.Mixed.Hearing

@[expose] public section

/-! Turn the key of an attached booklet into an earlier,
current or newly completed opening on the full journal. -/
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


inductive Speaker (E : Ledger F) (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) :
    Nat → Control.Role → Nat → Nat → Prop
  | old : Speaker E S t 0 .old S.first S.first
  | fresh {k : Nat} (e : FirstGap t k) :
    Speaker E S t (k+1) (Queue.kind (E.announce (S.script t) (S.position t k)))
      (S.position t k) (E.closeAt (S.script t) (S.position t k))

theorem kind_fresh (m : Message p) : Queue.kind m≠.old := by
  unfold Queue.kind;split <;> simp

theorem receives_key (v : ((S.sample J E t).notice key).present) :
    ∃ role i j, Speaker E S t key role i j := by
  cases key
  · exact ⟨_,_,_,.old⟩
  exact ⟨_,_,_,.fresh (Archive.heard v)⟩

namespace Speaker
variable (k₀ : Speaker E S t key role i j)
include k₀


theorem left : S.first≤i ∧ i≤j ∧ j≤headAt (S.script t) := by
  cases k₀ with
  | old => exact ⟨Nat.le_refl _,Nat.le_refl _,by rw [script,length_at];exact Nat.le_add_right _ _⟩
  | fresh => exact ⟨(bounds ..).1,E.range (bounds ..).2⟩

theorem at_index : S.position t (key-1)=i := by
  cases k₀ with
  | old => exact Journal.start _ _
  | fresh => rw [Nat.add_sub_cancel]

theorem old_iff : role=.old ↔ key=0 := by
  cases k₀ with
  | old => exact iff_of_true rfl rfl
  | fresh => exact iff_of_false (kind_fresh _) (by omega)

theorem role_eq (J : Dispatching F) : (S.sample J E t).kind key=role := by
  cases k₀ with
  | old => exact Booklet.kind_zero _
  | fresh e =>
    simp only [Booklet.kind,Archive.query e,Nat.succ_ne_zero,ite_false,
      Message.notice,Queue.kind]

theorem exact (J : Dispatching F) :
    (S.sample J E t).notice key=(Notice.sender E (S.script t) S.start role i).notice
      ((S.sample J E t).notice key).last := by
  cases k₀ with
  | old => rfl
  | fresh e => rw [Archive.query e,Notice.sender,ite_eq_right (kind_fresh _)];rfl

theorem placed (J : Dispatching F) (ok : Almanac.permitted L (S.script t)) :
    (S.sample J E t).clock key=block (F.changed (S.script t)) i := by
  change E.beat S.past t (key-1)=_
  rw [beat_read E ok, k₀.at_index]

theorem closes (J : Dispatching F) :
    S.position t (((S.sample J E t).notice key).last-1)=j := by
  cases k₀ with
  | old => exact Journal.start _ _
  | fresh e =>
    rw [Archive.query e]
    exact (E.settles e).2

theorem ended (J : Dispatching F) (ok : Almanac.permitted L (S.script t)) :
    (S.sample J E t).clock ((S.sample J E t).notice key).last=
      block (F.changed (S.script t)) j := by
  change E.beat S.past t (_-1)=_
  rw [beat_read E ok,k₀.closes J]

theorem close_before (J : Dispatching F) (x : FirstGap t h)
    (positive : S.first<S.position t h) :
    ((S.sample J E t).notice key).last≤h ↔ j<S.position t h := by
  cases k₀ with
  | old => exact iff_of_true (Nat.zero_le _) positive
  | @fresh k e =>
    rw [Archive.query e]
    change E.untilAt S.past t k<h ↔ _
    rw [←(show S.position t (E.untilAt S.past t k)=E.closeAt (S.script t) (S.position t k) from (E.settles e).2)]
    exact ⟨point_strict _ x,fun l => Nat.lt_of_not_ge (fun bad =>
      (Nat.not_le_of_gt l) (point_order _ _ bad))⟩

theorem ahead (J : Dispatching F) (x : FirstGap t k) :
    ((S.sample J E t).notice key).last<k+1 ↔ Notice.first role j (S.position t k) := by
  cases k₀ with
  | old =>
    have := (bounds S.past t k).1
    exact iff_of_true (Nat.succ_pos _) ((Nat.lt_or_eq_of_le this).imp id (fun a => ⟨a,rfl⟩))
  | @fresh l e =>
    rw [Archive.query e,Notice.first]
    simp only [kind_fresh,and_false,or_false,Message.notice,Nat.add_lt_add_iff_right]
    rw [←(show S.position t (E.untilAt S.past t l)=E.closeAt (S.script t) (S.position t l) from (E.settles e).2)]
    exact ⟨point_strict _ x,fun z => Nat.lt_of_not_ge (fun bad =>
      (Nat.not_le_of_gt z) (point_order _ _ bad))⟩

end Speaker

end Dossier
end
end GSH.Mixed.Cold

