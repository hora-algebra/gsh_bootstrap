module

public import GSH.Mixed.VFundsOld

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


theorem Phase.witness (h₀ : Phase J E v S w t) (all : Entire J E v)
    (endpoint : Attend (F.changed (S.script t)) (S.position t j))
    (size : m<p.L.d)
    (touched : S.uncut F t j m=some packet) :
    ∃ r, VPath F (S.script t) r (S.position t j) m ∧ Adequate F S t r := by
  let P := F.changed (S.script t)
  let z := S.position t j
  have valid := h₀.reached.valid
  have start : S.first≤z := (bounds S.past t j).1
  have bounds₀ : block P S.first≤block P z := Line.label_mono _ start
  rw [uncut,Pay.Tape.advance,span,capElapsed,ite_eq_left valid] at touched
  split at touched
  · next quick =>
    obtain ⟨r,c,_,_,low,now,post,_⟩ := Almanac.witnessed touched
    have ticks : block P r+m=block P z := by
      have step : block P r≤block P z := Line.label_mono _ low
      rcases now with ⟨eq,a⟩|⟨_,_,eq⟩
      · rw [eq,a];rfl
      rw [elapsed,ite_eq_left endpoint] at eq
      unfold P z at step ⊢;omega
    have early : S.first<r := by
      apply Nat.lt_of_not_ge
      intro bad
      have e₀ : block P r≤block P S.first := Line.label_mono _ bad
      rw [elapsed,ite_eq_left endpoint] at quick
      unfold P at e₀;unfold P z at ticks;omega
    have no : Cold.Pending (S.script t) r :=
      fun k lo => Cold.Pending.clear S.past t k (by unfold first at early;omega)
    exact ⟨r,VPath.of_ticks post no endpoint low ticks,fun bad =>
      (Nat.not_le_of_gt early bad).elim⟩
  next later =>
    obtain ⟨r,path,enough⟩ := h₀.wholeAt all touched
    have eq : block P r+m=block P z := by
      have z₀ := path.ticks
      rw [elapsed,ite_eq_left endpoint] at z₀ later
      unfold P z at bounds₀ ⊢
      omega
    obtain ⟨c,read₀⟩ := path.read
    exact ⟨r,VPath.of_ticks read₀ path.pending endpoint (Nat.le_trans path.early start) eq,enough⟩


end Dossier
end
end GSH.Mixed.Cold

