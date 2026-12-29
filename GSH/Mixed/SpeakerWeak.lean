module

public import GSH.Mixed.Speaker

@[expose] public section

/-!
The weak veto uses all occupied low slots, not the
set of successful applications. Slot endpoints are in letter
coordinates on both sides.
-/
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

namespace Speaker
variable (k₀ : Speaker E S t key role i j)
include k₀


theorem shown (J : Dispatching F) :
    ((S.sample J E t).notice key).present ↔
        (Notice.sender E (S.script t) S.start role i).present := by
  rw [k₀.exact J]
  rfl

theorem slot_test (J : Dispatching F) :
    ((S.sample J E t).kind key=.slot → ((S.sample J E t).notice key).weak) ↔
      (role=.slot → E.pilot.Qualified E.radius (S.script t) i) := by
  rw [k₀.role_eq]
  apply imp_congr_right
  intro slot
  have act := (S.sample J E t).slot.mp ((k₀.role_eq J).trans slot)
  cases k₀ with
  | old => contradiction
  | @fresh l g =>
    rw [Archive.query g] at act ⊢
    obtain ⟨ok,_,u⟩ := E.slot.mp act
    obtain ⟨a,c,d,x,_⟩ := PortRef.Owned.spots u
    rw [←x,(E.low_at ok d).1]
    rfl

theorem clear (J : Dispatching F) (ok : Almanac.permitted L (S.script t)) :
    Notice.quiet E (S.script t) S.first role i ↔
    ∀ l, ((S.sample J E t).notice l).present →
      ¬ (S.sample J E t).WeakRefusal E.times key l := by
  let B := S.sample J E t
  constructor
  · intro free l yes
    rintro ⟨⟨role₀,kind,front,back⟩,charge⟩
    have sl := B.slot.mp kind
    cases l with
    | zero => exact B.installed sl
    | succ l =>
      have gap := Archive.heard yes
      rw [Archive.query gap] at sl charge
      obtain ⟨_,_,u⟩ := E.slot.mp sl
      obtain ⟨a,c,d,x,_⟩ := PortRef.Owned.spots u
      have fin : S.position t (E.untilAt S.past t l)=c.output := by
        rw [←(E.low_at ok d).2,x]
        exact (E.settles gap).2
      rw [←x,(E.low_at ok d).1] at charge

      rw [Archive.time ok,k₀.placed J ok,←x] at front
      change B.clock key≤B.clock (E.untilAt S.past t l+1)+_ at back
      rw [k₀.placed J ok,Archive.time ok,fin] at back
      exact free ((k₀.role_eq J).symm.trans role₀) _ _ (by rw [x];exact (bounds ..).1)
        d front back charge
  intro free visit a c lo d front back pass
  have lim := d.owned.order.2
  rw [erase_head] at lim
  let l := localAt S.past t a.output
  obtain ⟨gap,v⟩ := receives (w:=S.past) (t:=t) lo (Nat.le_trans d.order lim)
  have x : S.position t l=a.output := v
  have fin : S.position t (E.untilAt S.past t l)=c.output := by
    rw [←(E.low_at ok d).2,←x]
    exact (E.settles gap).2
  have eq := Archive.query (J:=J) (S:=S) (E:=E) gap
  change B.notice (l+1)=(E.announce (S.script t) (S.position t l)).notice
    (E.untilAt S.past t l+1) at eq
  rw [x,(E.low_at ok d).1] at eq
  apply free (l+1) (by rw [eq];trivial)
  refine ⟨⟨(k₀.role_eq J).trans visit,B.slot.mpr ?_,?_,?_⟩,?_⟩
  · rw [eq];trivial
  · rw [Archive.time ok,k₀.placed J ok,x]
    exact front
  · rw [eq]
    change B.clock key≤B.clock (E.untilAt S.past t l+1)+_
    rw [k₀.placed J ok,Archive.time ok,fin]
    exact back
  rw [eq]
  exact pass

end Speaker

end Dossier
end
end GSH.Mixed.Cold

