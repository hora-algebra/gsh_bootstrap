module

public import GSH.Mixed.CursorRight

@[expose] public section

/-! Replay every finite observer on paired histories through
the latest issued payment. -/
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


def SameRead (J : Dispatching F) (E : Ledger F)
    (t t' : Incidence.Program α M V D₀ b Aux g.d) : Prop :=
  ∀ {A : AuditCap α M (Record D₀ M V b Aux) g.d} {X : Type}
    {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}
    (read : ((J.press E A phi).agenda.queries L).Reader),
    Covered J E A → ((J.press E A phi).agenda.queries L).Tests → Replay T read t t'

theorem Arrived.part (cover : Covered J E A)
    (h : Arrived J E S t) (hit : S.Due J E t key i d₀) :
    Pulse ((J.press E A phi).agenda.queries L) T (erase S.past) (t.take i) d₀.amount := by
  apply Arrived.payment (y:=t.drop i) (i:=key) (J:=J) (E:=E) cover
  · rw [List.take_append_drop];exact h
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left hit.1.positive.2]
  exact hit

namespace Mirror
variable (z₁ : Mirror J E S t S₁ t' q)
include z₁

theorem borders (e : FirstGap t i) (e' : FirstGap t' j)
    (eq : S.position t i=S₁.position t' j) (le : S.position t i≤q) :
    PrefixPair R.letter q (erase S.past) (t.take i) (t.drop i)
      (erase S₁.past) (t'.take j) (t'.drop j) := by
  have lo : headAt S.past=headAt S₁.past := z₁.base
  refine ⟨z₁.source.canonical,z₁.target.canonical,e.2,e'.2,?_,?_,?_,?_⟩
  · rw [erase_head,erase_head,lo]
  · unfold position point gap at eq
    omega
  · rw [head_advance,erase_head]
    exact le
  rw [List.append_assoc,List.take_append_drop,List.append_assoc,List.take_append_drop]
  simpa only [script,attach,erase_add,returns] using z₁.same.same

theorem discharge (op : Operative J E) (g : SameRead J E (erase S.past) (erase S₁.past))
    (a : S.Due J E t key i d₀) (normal : d₀.plan.mode≠Pay.Mode.terminalV)
    (e' : FirstGap t' j) (eq : S.position t i=S₁.position t' j) (le : S.position t i≤q) :
    let s₀ := S.advance F t i d₀.plan
    let s₁ := S₁.advance F t' j d₀.plan
    Mirror J E s₀ (t.drop i) s₁ (t'.drop j) q ∧
      SameRead J E (erase s₀.past) (erase s₁.past) := by
  obtain ⟨_,z⟩ := z₁.paid op a normal le e' eq
  have u₀ := (a.1.ordinary normal).1
  obtain ⟨base,start,cache,smooth⟩ := z₁.same.advance z₁.base z₁.cache u₀ e' eq le d₀.plan
  refine ⟨⟨z₁.source.paid a normal,z₁.target.paid z normal,base,start,cache,smooth⟩,?_⟩
  rw [advance_erase,advance_erase]
  intro cap Y field read cover test
  exact (z₁.borders u₀ e' eq le).replay test op.law (g read cover test)
    (z₁.source.part cover a) (z₁.target.part cover z)

end Mirror

end Dossier
end
end GSH.Mixed.Cold

