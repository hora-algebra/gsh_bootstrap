module

public import GSH.Mixed.VRemainder

@[expose] public section

/-! A low order identifies a real post, even when its source is a
retained ordinal in a previous state. The simultaneous forecast is
stored relative to the interruption site. -/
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


def Identified (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (key i q : Nat) (row : Row p) : Mandate p M V → Prop
  | .high _ _ => row.isH
  | .low π u b₀ => ∃ r place letter,
    F.readPost (erase w) r=some (place,letter) ∧
    (∀ j, r<j → ¬Paid w j) ∧
    (F.line (erase w)).chart.step r u=i ∧
    (key=0 → p.L.R≤u) ∧ π=letter.plan ∧
    ((u=0 ∧ π.goal=b₀) ∨ π.goal.adjust p.L u=some b₀) ∧
    row=⟨letter.forecast,place.shift (q:Int)⟩

theorem Identified.attend
    (yes : Identified F (S.script t) key (S.position t slot) q row o.plan)
    (travel : F.Travel S.past t slot h o)
    (stop : Attend (F.changed (S.script t)) q) (earlier : S.position t slot≤q) :
    Attend (F.changed (S.script t)) (S.position t slot) := by
  rcases travel.2.2.2 with n|n
  · exact n.2.1
  have v := travel.2.1
  have end₀ := n.2.2.1
  cases eq : o.plan with
  | high a g =>
    rw [eq] at v end₀
    change g=.terminal at end₀
    subst g;contradiction
  | low π u g =>
    rw [eq] at yes
    obtain ⟨r,z,letter,read,none,step,_⟩ := yes
    have point : Attend (F.changed (S.script t)) r := occupied read
    have same : (F.changed (S.script t)).Common (F.line (erase (S.script t))) r := by
      refine ⟨rfl,fun _ _ _ => rfl,?_,fun _ _ => rfl,rfl⟩
      intro i l _
      simp [Almanac.changed,Journal.route,none _ l]
    exact Orbit.add point ⟨Nat.lt_of_le_of_lt earlier stop.1,u,
      (same.orbit (Nat.le_refl _) _).trans step⟩

theorem stored_ink (hold : S.start.owner=some f)
    (label : designated S.start.past=some (row,k)) :
    (S.sample J E t).notice 0=Message.notice
      (Message.old (some (Beacon.Past.stored (row.shift (-(S.first:Int))),k))) 0 := by
  change Message.notice (Queue.startMessage S.start S.first) _=_
  rw [Queue.startMessage,Start.held,hold,label]
  rfl

theorem cache_sign (U : Beacon.Tables p) (place : Position p) (i q : Nat)
    (letter : RightPacket p M V) :
    vMark (Beacon.Past.stored
      ((Row.mk letter.forecast (place.shift ((i:Int)%U.total))).shift (-(i:Int)))) q =
      ⟨letter.forecast,place.shift (q:Int)⟩ := by
  apply Row.revealed
  simp only [vMark,Archive.localField,Beacon.Past.stored,Row.shift,Row.reveal]
  congr 1
  rw [Position.shifted U.channel,Archive.base U.channel,Forecast.Table.shift_twice,
    Int.zero_add,Position.shifted U.channel,Position.shifted U.channel,
    Position.shifted U.channel,Forecast.Table.shift_twice,Forecast.Table.shift_twice]
  have z : EqAt U (-((i:Int)%U.total)) q (-(i:Int)+q) := by
    unfold EqAt
    rw [Int.sub_eq_add_neg,Int.neg_neg,Int.add_emod_emod,show -(i:Int)+q+i=q by omega]
  have eq := Transport.shift_eq z place
  rw [Int.neg_neg,Position.twice U.channel] at eq
  rw [←Position.shifted U.channel,eq,Position.shifted U.channel]

end Dossier
end
end GSH.Mixed.Cold

