module

public import GSH.Mixed.HHFuture
public import GSH.Mixed.InUse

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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {h i₀ key y₀ p₀ : Nat}
namespace Dossier


theorem final_gap (one : One t) (z : Through t) (g : FirstGap t k) : k<t.length := by
  rcases Nat.eq_or_lt_of_le g.1 with same|small
  · have u := g.clear one
    rw [same,List.take_length,z.count] at u
    contradiction
  exact small

theorem slot_live (e : (E.announce w i).isSlot) :
    (E.announce w i).present ∧ i≤headAt w := by
  obtain ⟨ok,j,u⟩ := E.slot.mp e
  obtain ⟨a,c,d,rfl,_⟩ := PortRef.Owned.spots u
  have v := u.order
  rw [erase_head] at v
  rw [(E.low_at ok d).1]
  exact ⟨trivial,by omega⟩

theorem terminal_checks {K Y W : Type} (B : Booklet p K Y W) (A : FrameTimes) (U : Beacon.Tables p)
    (present : (B.notice key).present)
    (time : (B.episode A U).Timely key)
    (last : (B.request key).terminal=true)
    (slot : B.kind key=.slot) :
    (B.episode A U).Wins key ↔
      (∀ m, (B.notice m).present → ¬B.PastRefusal A U key m) ∧
      (∀ m, (B.notice m).present → ¬B.FutureRefusal A U key m) := by
  rw [B.one_check A U present time,last]
  constructor
  · intro h
    have n (j : Nat) (k : B.Reject A U key j) : False := h.2 ⟨j,B.earlier A U time k,k⟩
    exact ⟨fun l m p => n l ⟨m,.inl p⟩,fun l m p => n l ⟨m,.inr (.inr p)⟩⟩
  rintro ⟨a,b⟩
  refine ⟨by simp,?_⟩
  rintro ⟨j,_,m,d|d|d⟩
  · exact a j m d
  · have bad := d.1.1
    rw [slot] at bad
    contradiction
  exact b j m d

namespace Speaker
variable (k₀ : Speaker E S t key role i j)
include k₀


theorem last (J : Dispatching F) (one : One t) (z : Through t) :
    ((S.sample J E t).notice key).last≤t.length := by
  cases k₀ with
  | old => exact Nat.zero_le _
  | fresh e =>
    rw [Archive.query e]
    exact final_gap one z (E.settles e).1

theorem finalTime (ok : Almanac.permitted L (S.script t))
    (z : J.applyFor E S.past S.start t key t.length d₀)
    (one : One t) (sealed : Through t) (done : d₀.plan.mode=Pay.Mode.terminalV) :
    (S.poll J E t).Timely key ↔
      (role=.visit → block (F.changed (S.script t)) i+E.times.mature≤
        block (F.changed (S.script t)) (headAt (S.script t))) ∧
      block (F.changed (S.script t)) (headAt (S.script t))≤
        block (F.changed (S.script t)) i+E.times.terminal := by
  have call := Dispatching.charge (A:=Capsule.still _) z
  change (S.sample J E t).request key=_ at call
  have size : (S.sample J E t).size=t.length := rfl
  rw [poll,Booklet.precise]
  simp only [call,Shots.report,done,decide_true,k₀.last J one sealed,size,k₀.role_eq,
    k₀.placed J ok,Archive.time ok,position_last,erase_head,Nat.le_refl,true_implies,true_and]

end Speaker

end Dossier
end
end GSH.Mixed.Cold

