module

public import GSH.Mixed.SpeakerSign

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

namespace Speaker
variable (k₀ : Speaker E S t key role i j)
include k₀


theorem forward (ok : Almanac.permitted L (S.script t))
    (z : J.applyFor E S.past S.start t key h d₀)
    (plain : d₀.plan.mode≠Pay.Mode.terminalV) (last : FirstGap t h) :
    Notice.forward E (S.script t) (Notice.sender E (S.script t) S.start role i)
      role j (S.position t h) d₀.plan.aim.general ↔
      ∀ l, ((S.sample J E t).notice l).present →
        ¬(S.sample J E t).FutureRefusal E.times U key l := by
  constructor
  · intro good l present bad
    cases l with
    | zero => exact (Nat.not_lt_zero _) bad.1
    | succ l =>
      have gap := Archive.heard present
      obtain ⟨a,b,c,d,f⟩ := (k₀.compare_at ok gap z plain last).mp bad
      rw [Archive.query gap] at present
      exact f (good _ a b present c d)

  intro free l gt lt offer test ex
  have lo : S.first≤l := by
    have := k₀.left
    rcases gt with g|g <;> omega
  have hi : l≤headAt (S.script t) := Nat.le_trans (Nat.le_of_lt lt) (bounds _ _ h).2
  let j₀ := localAt S.past t l
  obtain ⟨gap,eq⟩ := receives (w:=S.past) (t:=t) lo hi
  change FirstGap t j₀ at gap
  change S.position t j₀=l at eq
  apply Classical.byContradiction
  intro no
  apply free (j₀+1)
  · rw [Archive.query gap,eq];exact offer
  apply (k₀.compare_at ok gap z plain last).mpr
  rw [eq]
  exact ⟨gt,lt,test,ex,no⟩

theorem punctual (ok : Almanac.permitted L (S.script t))
    (z : J.applyFor E S.past S.start t key h d₀)
    (plain : d₀.plan.mode≠Pay.Mode.terminalV) (last : FirstGap t h)
    (pos : S.first<S.position t h) :
    (S.poll J E t).Timely key ↔ j<S.position t h ∧
      (role=.visit → block (F.changed (S.script t)) i+E.times.mature≤
        block (F.changed (S.script t)) (S.position t h)) := by
  have call := Dispatching.charge (A:=Capsule.still _) z
  change (S.sample J E t).request key=_ at call
  have size : (S.sample J E t).size=t.length := rfl
  rw [poll,Booklet.precise]
  simp only [call,Shots.report,plain,decide_false,(show (false=true) ↔ False by simp),
    k₀.close_before J last pos,size,last.1,k₀.role_eq,k₀.placed J ok,
    Archive.time ok,false_implies,and_true,true_and]

end Speaker

end Dossier
end
end GSH.Mixed.Cold

