module

public import GSH.Mixed.Untagged
public import GSH.Mixed.Core.BlockShift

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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


/-- w is the true sequence of marked general payments, as
opposed to the replacement script used for recent facts. -/
structure Held (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S : RegisterState α M V D₀ b Aux g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  text : erase S.past=erase w
  pair : S.past=w ∨ (Attend (F.changed (S.script t)) S.first ∧
          Attend (F.changed (attach w t)) S.first)

namespace Held
variable (h : Held F S w t)
include h

theorem length : headAt w=S.first := by
  rw [←erase_head,←h.text,erase_head];rfl

theorem same : erase (S.script t)=erase (attach w t) := by
  simp only [script,attach,erase_add,h.text]

theorem link : (F.changed (S.script t)).Common (F.changed (attach w t)) S.first := by
  have a : (F.changed (S.script t)).Common (F.line (erase (S.script t))) S.first :=
    Journal.after _ _ _
  have b := Journal.after (F.line (erase (attach w t))) w t
  rw [h.same] at a
  rw [h.length] at b
  have z : (F.changed (attach w t)).Common (F.line (erase (attach w t))) S.first := b

  have e := z.symmetric
  refine ⟨a.stop.trans e.stop,?_,?_,fun l low => (a.threshold _ low).trans (e.threshold _ low),
    a.wait.trans e.wait⟩
  · intro l low hi
    rw [a.tail l low hi]
    exact e.tail _ (by rwa [←a.threshold _ (Nat.le_refl _)]) (by rwa [←a.stop])
  · intro l low hi
    rw [a.post l low hi]
    exact e.post _ low (by rwa [←a.stop])

theorem raw (g : Alive (F.changed (S.script t)) i) :
    Alive (F.changed (attach w t)) i := by
  unfold Almanac.changed at *
  rw [←h.same]
  exact g

theorem count (f : S.first≤i) :
    block (F.changed (S.script t)) i+block (F.changed (attach w t)) S.first=
      block (F.changed (attach w t)) i+block (F.changed (S.script t)) S.first := by
  rcases h.pair with x|⟨a,b⟩
  · rw [script,x]
  have v := Line.Through.blocks (Or.inl a.2 :
    (F.changed (S.script t)).Through _ S.first) a.1 f
  have w' := Line.Through.blocks (Or.inl b.2 :
    (F.changed (attach w t)).Through _ S.first) b.1 f
  rw [h.link.label (Nat.le_refl _)] at v
  unfold block
  omega

theorem attend (f : S.first≤i) :
    Attend (F.changed (S.script t)) i ↔ Attend (F.changed (attach w t)) i := by
  rcases h.pair with x|⟨a,b⟩
  · rw [script,x]
  constructor
  · intro l
    obtain ⟨q,k,e⟩ := Orbit.suffix a l f
    rw [h.link.stop] at q
    rw [h.link.orbit (Nat.le_refl _)] at e
    exact Orbit.add b ⟨q,k,e⟩
  intro l
  obtain ⟨q,k,e⟩ := Orbit.suffix b l f
  rw [←h.link.stop] at q
  rw [←h.link.orbit (Nat.le_refl _)] at e
  exact Orbit.add a ⟨q,k,e⟩

end Held


end Dossier
end
end GSH.Mixed.Cold

