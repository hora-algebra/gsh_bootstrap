module

public import GSH.Mixed.VNewInk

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


theorem Phase.classify (ph : Phase J E v S w t) (typed : Archive.Typed E)
    (draw : (J.pages E S.past S.start).draw t key slot=some o)
    (current : Attend (F.changed (S.script t)) q) (before : S.position t slot≤q) :
    Identified F (S.script t) key (S.position t slot) q
      (vMark ((S.sample J E t).notice key).row q) o.plan := by
  cases key with
  | zero =>
    obtain ⟨rfl,ticket⟩ := Dispatching.ordered_base.mp draw
    exact ph.identify ticket q
  | succ i =>
    obtain ⟨_,canonical,_,_,ticket⟩ := Dispatching.ordered_slot.mp draw
    have frozen : ∀ k, S.position t slot<k → ¬Paid (S.script t) k := by
      intro a l
      rw [script,attach,full]
      have := (bounds S.past t slot).1
      exact fun bad => Nat.not_lt_of_ge bad.bounds.2 (Nat.lt_of_le_of_lt this l)
    rw [Archive.query canonical]
    exact identify_new typed ph.reached.valid current.alive before frozen ticket

theorem Bill.classified (loan : Bill J E S x t key h d₀ slot o e)
    (op : Operating J E) (ph : Phase J E v S w (x++t)) :
    Identified F (S.script (x++t)) key (S.position (x++t) slot) (S.first+headAt x)
      (inkRow J E S x t key) o.plan := by
  have z := ph.classify op.typed loan.drawn loan.finish (point_order _ _ loan.earlier)
  rw [show S.position (x++t) x.length=S.first+headAt x from cut _ _ _] at z
  exact z

theorem VSlot.old (old : VSlot J E v q S w x a₀)
    (pay : S.Due J E (x++rest v q) key (x.length+h) d₀) (le : key≤x.length) :
    Saved J E S x (rest v q) key h d₀ := by
  have clean : seals (prior v q)=0 := (FirstGap.valid old.in_text).clear old.phase.entire.segment.2
  rw [←old.waiting.place,seals_append] at clean
  exact ⟨pay,(old.due pay le).2.imp And.right And.left,old.canonical,by omega,old.phase.reached⟩

theorem VSlot.rank (old : VSlot J E v q S w x a₀)
    (pay : S.Due J E (x++rest v q) key j d₀) (le : key≤x.length)
    (draw : (J.pages E S.past S.start).draw (x++rest v q) key slot=some o) :
    slot≤x.length := by
  rcases (old.due pay le).2 with ⟨_,rfl⟩|⟨lt,_⟩
  · obtain rfl := (Dispatching.ordered_base.mp draw).1
    exact Nat.zero_le _
  have hi := drawn_early old.phase.reached.valid draw
  apply Nat.le_of_not_gt
  intro bad
  have monotone : E.beat S.past (x++rest v q) x.length≤E.beat S.past (x++rest v q) slot := by
    simp only [beat_read E old.phase.reached.valid]
    exact Line.label_mono _ (point_order _ _ (Nat.le_of_lt bad))
  unfold vGap at lt
  omega

end Dossier
end
end GSH.Mixed.Cold

