module

public import GSH.Mixed.SpeakerAdmit
public import GSH.Mixed.Geom.SmoothRecords

@[expose] public section

/-! Prefix transport up to a genuine visit through a neutral change of spelling. -/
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


structure Operative (J : Dispatching F) (E : Ledger F) : Prop where
  law : Laws T
  prompt : F.SmoothPrompt J.S J.B
  voice : E.voice=F.voices U J.prompt
  tuned : Tuned E

theorem Operative.typed (h : Operative J E) : Archive.Typed E := Archive.typed h.voice

namespace Hearing
variable (dₓ : Hearing J E w u r role i j k hit o) (h : SmoothSite F r w v q) (end₀ : hit≤q)
include dₓ h end₀

omit h in
theorem elapsed (fresh : role≠.old) :
    block (F.changed w) i+(E.times.near+E.times.delay)≤block (F.changed w) q :=
  Nat.le_trans (dₓ.waited.resolve_left fresh) ((F.changed w).label_mono end₀)

theorem opening (op : Operative J E) (fresh : role≠.old) :
    E.announce w i=E.announce v i ∧ E.closeAt w i=E.closeAt v i ∧ E.closeAt w i<q := by
  have e := dₓ.elapsed end₀ fresh
  exact E.smooth_message h op.prompt op.voice op.tuned dₓ.past (by omega)

theorem announced (op : Operative J E) :
    Notice.sender E w u role i=Notice.sender E v u role i := by
  simp only [Notice.sender]
  split
  · rfl
  next fresh => rw [(dₓ.opening h end₀ op fresh).1]

theorem qualified (op : Operative J E) (fresh : role≠.old) :
    E.pilot.Qualified E.radius w i ↔ E.pilot.Qualified E.radius v i := by
  have e := dₓ.elapsed end₀ fresh
  have := E.first
  have := E.wait
  exact h.qualified op.tuned dₓ.past (by omega) (by omega)

end Hearing

end
end GSH.Mixed.Cold
