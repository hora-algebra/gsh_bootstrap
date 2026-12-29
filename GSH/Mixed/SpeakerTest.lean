module

public import GSH.Mixed.SpeakerForward

@[expose] public section

/-! A decomposition of wins into a prior verdict, a weak
clearance and a future condition. No final time restriction
is imposed separately on a past vote. -/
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


theorem checks {K Y W : Type} (B : Booklet p K Y W) (A : FrameTimes) (U : Beacon.Tables p)
    (present : (B.notice key).present)
    (time : (B.episode A U).Timely key)
    (ordinary : (B.request key).terminal=false) :
    (B.episode A U).Wins key ↔
      (B.kind key=.slot → (B.notice key).weak) ∧
      (∀ m, (B.notice m).present → ¬B.PastRefusal A U key m) ∧
      (∀ m, (B.notice m).present → ¬B.WeakRefusal A key m) ∧
      (∀ m, (B.notice m).present → ¬B.FutureRefusal A U key m) := by
  rw [B.one_check A U present time,ordinary]
  simp only [true_implies]
  apply and_congr Iff.rfl
  constructor
  · intro h
    have n (j : Nat) (k : B.Reject A U key j) : False := h ⟨j,B.earlier A U time k,k⟩
    exact ⟨fun l m p => n l ⟨m,.inl p⟩,fun l m p => n l ⟨m,.inr (.inl p)⟩,
      fun l m p => n l ⟨m,.inr (.inr p)⟩⟩
  rintro ⟨a,b,c⟩ ⟨j,_,m,d|d|d⟩
  · exact a j m d
  · exact b j m d
  exact c j m d

namespace Speaker
variable (k₀ : Speaker E S t key role i j)
include k₀


theorem checks_before (typed : Archive.Typed E) (ok : Almanac.permitted L (S.script t))
    (gap : FirstGap t k) (le : i≤S.position t k) :
    Notice.current J E (S.script t) S.start S.first role i j (S.position t k) o ↔
      (J.pages E S.past S.start).draw t key k=some o ∧
      ∀ m, ((S.sample J E t).notice m).present →
        ¬(S.sample J E t).PastRefusal E.times U key m := by
  cases k₀ with
  | old =>
    have eq : S.first=S.position t k ↔ k=0 := by
      rw [←(show S.position t 0=S.first from Journal.start ..)]
      exact ⟨fun e => Nat.le_zero.mp (Nat.le_of_not_gt (fun lt => Nat.ne_of_lt
        (point_strict _ gap lt) e)),fun e => by rw [e]⟩
    rw [Dispatching.ordered_base]
    simp only [Notice.current,eq,kind_fresh,false_and,or_false,true_and]
    exact ⟨fun z => ⟨z,fun _ _ e => Nat.not_lt_zero _ e.1⟩,And.left⟩
  | @fresh l e =>
    have ord : l≤k := Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt (point_strict _ e lt) le)
    rw [Dispatching.ordered_slot]
    simp only [Notice.current,kind_fresh,false_and,false_or,true_and]
    have check := Archive.prior (J:=J) (S:=S) typed ok e
    constructor
    · rintro ⟨a,d⟩
      obtain ⟨pass,clear⟩ := check.mpr a
      exact ⟨⟨pass,e,gap,ord,d⟩,clear⟩
    rintro ⟨⟨pass,_,_,_,d⟩,clear⟩
    exact ⟨check.mp ⟨pass,clear⟩,d⟩

end Speaker

end Dossier
end
end GSH.Mixed.Cold

