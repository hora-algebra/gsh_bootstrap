module

public import GSH.Mixed.VReplayBill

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

theorem VPath.same
    (way : VPath F w r q m) (common : CommonSite F i w v N)
    (earlier : i≤N) (before : q≤N) :
    VPath F v r q m := by
  obtain ⟨z,seen⟩ := way.read
  have e := Nat.le_trans way.early before
  refine VPath.of_ticks (common.post_exact e seen) ?_ ((common.same_visit before).mp way.endpoint)
    way.early ?_
  · intro a old
    by_cases hi : a≤N
    · exact mt (common.tags _ hi).mpr (way.pending _ old)
    exact common.following a (Nat.lt_of_le_of_lt earlier (Nat.lt_of_not_ge hi))
  rw [←common.same_block before,←common.same_block e]
  exact way.ticks

theorem Adequate.same
    (ready : Adequate F S t r)
    (common : CommonSite F S.first (S.script t) (S.script t') N)
    (early : S.first≤N) :
    Adequate F S t' r := by
  intro old
  obtain ⟨att,data⟩ := ready old
  have near := common.through_visit att early
  rw [←common.same_elapsed old early,←near.same_newer]
  exact ⟨(common.same_visit early).mp att,data⟩

theorem CanIssue.same (offer : CanIssue F w a₀ q name row f)
    (common : CommonSite F i w v N) (early : i≤N) (before : q≤N) :
    CanIssue F v a₀ q name row f := by
  cases f with
  | inl h => exact offer
  | inr y =>
    obtain ⟨a,b,c⟩ := y
    obtain ⟨r,g,after,way,rank,width,lo,paid,z,read,sgn⟩ := offer
    exact ⟨r,g,after,way.same common early before,rank,width,lo,paid,z,
      common.post_exact (Nat.le_trans way.early before) read,sgn⟩

theorem OnRoute.same (offer : OnRoute F w r q name f)
    (common : CommonSite F i w v N) (early : i≤N) (before : q≤N) :
    OnRoute F v r q name f := by
  intro y
  obtain ⟨rank,n,way,budget,keep⟩ := offer y
  exact ⟨rank,n,way.same common early before,budget,keep⟩


end Dossier
end
end GSH.Mixed.Cold

