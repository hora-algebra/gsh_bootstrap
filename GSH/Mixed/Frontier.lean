module

public import GSH.Mixed.EchoSame

@[expose] public section

/-!
At the admission under review, every earlier low that can still
matter is far enough back that its exact orientation is known.
Keep its actual weak test as a function of the hypothetical
suffix table.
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


structure Frontier (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat) : Prop where
  ok : Almanac.permitted L w
  here : Attend (F.changed w) q
  tuned : Tuned E
  cap : E.radius≤capacity p
  large : 10^6≤E.times.near
  room : block (F.changed w) q + 2*E.radius≤block (F.changed w) (headAt w)
  barren : ∀ a c : PortRef α M V D₀ b Aux g.d, a.Own c L (erase w) →
    block (F.changed w) a.output≤block (F.changed w) q + E.times.near →
    block (F.changed w) q≤block (F.changed w) c.output + E.times.near →
    ¬E.pilot.Qualified E.radius w a.output

namespace EchoTable

def Early (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat)
    (a c : PortRef α M V D₀ b Aux g.d) (σ : Echo U) :=
  a.Own c L (erase w) ∧
    block (F.changed w) c.output+E.times.near<block (F.changed w) q ∧
    reserved E w q a c σ

theorem Early.actual (h : Frontier E w q) (early : a.output<q)
    (own : a.Own c L (erase w)) :
    E.pilot.Qualified E.radius w a.output ↔ Early E w q a c (after F w q) := by
  have old : block (F.changed w) a.output≤block (F.changed w) q :=
    (F.changed w).label_mono (Nat.le_of_lt early)
  by_cases late : block (F.changed w) c.output+E.times.near<block (F.changed w) q
  · exact (qualify h.ok own h.cap
      (CommonSite.is_after (w:=w) (F:=F) (by omega)) h.room).trans
      ⟨fun yes => ⟨own,late,yes⟩,fun good => good.2.2⟩
  exact iff_of_false (h.barren a c own (by omega) (by omega)) (fun e => late e.2.1)

theorem Early.send (h : CommonSite F r w v q) (tuned : Tuned E)
    (large : 10^6≤E.times.near) (start : r≤a.output)
    (yes : Early E w q a c σ) :
    Early E v q a c σ := by
  obtain ⟨own,far,res⟩ := yes
  have old : block (F.changed w) a.output≤block (F.changed w) c.output :=
    (F.changed w).label_mono own.order
  have own' := h.owns own start (by omega)
  have late := CommonSite.is_after (w:=w) (F:=F) (i:=c.output) (q:=q) (by omega)
  exact ⟨own',by rwa [←h.same_block (Nat.le_of_lt late),←h.same_block (Nat.le_refl _)],
    h.reservation tuned (by omega) own own' far res⟩

theorem Early.order (h : Early E w q a c σ) : c.output<q := by
  exact CommonSite.is_after (w:=w) (F:=F) (by have := h.2.1;omega)

end EchoTable
end
end GSH.Mixed.Cold
