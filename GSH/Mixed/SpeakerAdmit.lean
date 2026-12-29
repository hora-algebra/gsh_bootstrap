module

public import GSH.Mixed.SpeakerBill

@[expose] public section

/-! Completeness in coordinates, with automatic recovery of the local symbolic key. -/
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


theorem on_air (d : Hearing J E (S.script t) S.start S.first role i j anchor hit o) :
    ∃ key, Speaker E S t key role i j := by
  rcases d.issue with ⟨r,g,u,_⟩ | ⟨r,g,_⟩
  · subst j i role;exact ⟨_,.old⟩
  have a : Attend (F.changed (S.script t)) anchor := d.seat
  have c : anchor≤headAt (S.script t) := by
    have v : anchor<F.stop (erase (S.script t)) := a.1
    have m := F.within _ d.ok
    rw [erase_head] at m
    omega
  obtain ⟨e,n⟩ := receives (w:=S.past) (t:=t) d.past (Nat.le_trans d.early c)
  have h : S.position t (localAt S.past t i)=i := n
  have k := Speaker.fresh (E:=E) (S:=S) e
  rw [h,g,r] at k
  exact ⟨_,k⟩

theorem honored (typed : Archive.Typed E) (c : Canonical (erase S.past))
    (e : FirstGap t h)
    (d : Hearing J E (S.script t) S.start S.first role i j anchor (S.position t h) o)
    (allow : S.admitted F t h o.plan) :
    ∃ key, S.Granted J E t key h (bill T (S.script t) anchor (S.position t h) o) := by
  obtain ⟨key,z⟩ := on_air d
  obtain ⟨g,l⟩ := receives (w:=S.past) (t:=t) (Nat.le_trans d.past d.early)
    (Nat.le_trans (Nat.le_of_lt d.target.1) (bounds S.past t h).2)
  have w : S.position t (localAt S.past t anchor)=anchor := l
  rw [←w] at d ⊢
  rw [invoice_at c g e o]
  exact ⟨key,z.release typed g e d allow⟩


end Dossier
end
end GSH.Mixed.Cold

