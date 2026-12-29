module

public import GSH.Mixed.VWitness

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


theorem debit_after (claim : J.all w i j=some o) (low : o.plan=.low π m goal)
    (live : Alive (F.line (erase w)) j) :
    m=0 ∧ i<j := by
  rw [Dispatching.all] at claim
  split at claim
  · obtain ⟨_,_,_,_,h⟩ := Almanac.h_valid.mp claim
    rw [highResult] at h
    split at h
    · cases h;contradiction
    contradiction
  obtain ⟨a,c,owns,rfl⟩ := Dispatching.low_valid claim
  rw [J.low_own owns] at claim
  split at claim
  · contradiction
  split at claim
  · obtain ⟨ok,eq⟩ := (Almanac.v_spec owns).mp (Almanac.v_valid claim)
    rw [portPost] at eq
    split at eq
    · next seen =>
      have lt := (owns.end_known.post ok seen).1
      have early := owns.order
      rw [Almanac.askV,billV] at claim
      split at claim
      · cases claim;cases low;exact ⟨rfl,by omega⟩
      contradiction
    next unseen =>
      have u := (search (F.line (erase w)).site (F.line (erase w)).bound c.output).least j
        (by omega) live.1 live.2
      exact (unseen (Nat.lt_of_le_of_lt u live.1)).elim
  rw [Almanac.askU] at claim
  split at claim
  · obtain ⟨_,_,m⟩ := Option.bind_eq_some_iff.mp claim
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp m
    split at e
    · cases e;contradiction
    contradiction
  contradiction


end Dossier
end
end GSH.Mixed.Cold

