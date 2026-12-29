module

public import GSH.Mixed.VAccess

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


theorem VPath.of_ticks {z : Cached p M V} (read : F.readPost (erase w) r=some z)
    (pending : Cold.Pending w r) (endpoint : Attend (F.changed w) q) (low : r≤q)
    (ticks : block (F.changed w) r+m=block (F.changed w) q) :
    VPath F w r q m := by
  have source : Attend (F.changed w) r := occupied read
  obtain ⟨_,b,eq⟩ := Orbit.suffix source endpoint low
  have z₁ : block (F.changed w) q=block (F.changed w) r+b :=
    (F.changed w).proceed (Classical.choose_spec source.2) eq endpoint.1
  have k : b=m := by omega
  exact ⟨⟨_,read⟩,pending,endpoint,
    ((pending.after _).orbit (Nat.le_refl _) _).symm.trans (k ▸ eq)⟩

theorem Phase.wholeAt (h₀ : Phase J E v S w t) (all : Entire J E v)
    (noted : S.table m=some packet) :
    ∃ r, VPath F (S.script t) r S.first m ∧ Adequate F S t r := by
  have src := all.caches h₀.reached h₀.text
  have fill := all.filled h₀.reached h₀.text
  have orig := src noted
  obtain ⟨r,z,_,low,ticks,post,_,past⟩ := src noted
  have owner : Attend (F.changed (S.script t)) S.first := by
    rcases h₀.previous.endClass with ⟨early,_⟩|⟨_,b,_⟩
    · obtain ⟨_,_,_,_,_,_,lt,_⟩ := Almanac.post_valid post
      omega
    exact b
  have live := (h₀.present Quiet.initial (Nat.le_refl _) (Nat.le_add_right _ _)).mp owner
  have u := h₀.current live post low past
  have bal := u.balance _ (Nat.le_refl _) low
  have step : VPath F (S.script t) r S.first m :=
    VPath.of_ticks (h₀.word ▸ post) (h₀.untagged_from past) owner low (by omega)
  refine ⟨_,step,fun _ => ⟨owner,?_⟩⟩
  intro k size within
  rw [step.time] at within
  have old := u.shared (m:=m) (by rw [elapsed,ite_eq_left live];omega)
  have same : F.newer v S.first k=F.newer (S.script t) S.first k := by
    simpa only [Pay.Tape.cut,ite_eq_left (Nat.lt_succ_of_le within)] using congrFun old k
  rw [←same]
  apply option_eq
  intro item
  exact ⟨fun a => Origin.actual u.left live (src a) size,fun a =>
    fill noted within (orig.younger live within a)⟩


end Dossier
end
end GSH.Mixed.Cold

