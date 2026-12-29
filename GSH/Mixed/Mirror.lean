module

public import GSH.Mixed.SoundPaid
public import GSH.Mixed.Geom.SmoothAdvance

@[expose] public section

/-! Paired chronological runs at word boundaries with identical
retained appointments but possibly different administrative symbols. -/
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


structure Mirror (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (t' : Incidence.Program α M V D₀ b Aux g.d) (q : Nat) : Prop where
  source : Arrived J E S t
  target : Arrived J E S₁ t'
  base : S.first=S₁.first
  start : S.start=S₁.start
  cache : S.cache=S₁.cache
  same : SmoothSite F S.first (S.script t) (S₁.script t') q

namespace Mirror
variable (z₁ : Mirror J E S t S₁ t' q)
include z₁

theorem symm : Mirror J E S₁ t' S t q :=
  ⟨z₁.target,z₁.source,z₁.base.symm,z₁.start.symm,z₁.cache.symm,by
    rw [←z₁.base];exact z₁.same.symm⟩

theorem charged (op : Operative J E) (a : S.Granted J E t key i d₀)
    (normal : d₀.plan.mode≠Pay.Mode.terminalV) (before : S.position t i≤q)
    (gap : FirstGap t' j) (eq : S.position t i=S₁.position t' j) :
    ∃ key', S₁.Granted J E t' key' j d₀ := by
  obtain ⟨role,i₀,c₀,k,o,_,_,_,yes,rfl⟩ := a.hears op.typed z₁.source.canonical normal
  have moved := yes.smooth z₁.same before op
  rw [z₁.start,z₁.base,eq] at moved
  have canon := z₁.target.canonical
  have adm := (z₁.same.admit z₁.base z₁.cache eq before o.plan).mp a.allowed
  rw [yes.same_bill z₁.same before op.law,eq]
  exact honored op.typed canon gap moved adm

theorem exists_hit (before : S.position t i≤q) :
    FirstGap t' (localAt S₁.past t' (S.position t i)) ∧
      S.position t i=S₁.position t' (localAt S₁.past t' (S.position t i)) := by
  have lo : S₁.first≤S.position t i := z₁.base ▸ (show S.first≤S.position t i from (bounds ..).1)
  have hi : q≤headAt (erase (S₁.script t')) := z₁.same.same.lengths.2
  rw [erase_head] at hi
  obtain ⟨b,d⟩ := receives (w:=S₁.past) (t:=t') lo (Nat.le_trans before hi)
  exact ⟨b,d.symm⟩

end Mirror

end Dossier
end
end GSH.Mixed.Cold

