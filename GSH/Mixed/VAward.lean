module

public import GSH.Mixed.VMargin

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


def retired (E : Ledger F) (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d) (key : Nat) :=
  key=0 ∨
    E.beat S.past (x++t) (key-1)+vGap E<E.beat S.past (x++t) x.length

theorem Granted.retirement (d : S.Granted J E (x++t) key h d₀)
    (u : retired E S x t key) :
    let P := S.sample J E (x++t)
    (P.notice key).last≤x.length ∧
      (key=0 ∨ P.clock (P.notice key).last+E.times.near<P.clock (x.length+1)) := by
  dsimp only
  rcases u with rfl|late
  · rw [Booklet.bottom]
    exact ⟨Nat.zero_le _,.inl rfl⟩
  let P := S.sample J E (x++t)
  have k := d.span22
  change P.clock key+vGap E<P.clock (x.length+1) at late
  have active : P.clock (P.notice key).last+E.times.near<P.clock (x.length+1) := by
    unfold vGap at late;unfold P at *;omega
  refine ⟨Nat.le_of_not_gt (fun bad => ?_),.inr active⟩
  have := P.ordered (show x.length+1≤(P.notice key).last from bad)
  omega

namespace VFlow
variable (flow : VFlow F S x S₁ t i j)
include flow


theorem relay (ok : Equipped J E)
    (old : S.Granted J E (x++t) key (x.length+h) d₀) (u : retired E S x t key)
    (paid : J.applyFor E S₁.past S₁.start t 0 h d₁)
    (mode : d₀.plan.mode=d₁.plan.mode)
    (gen : d₀.plan.aim.general=d₁.plan.aim.general)
    (hear : ((S₁.sample J E t).notice 0).present)
    (life : ((S₁.sample J E t).notice 0).life=capacity p)
    (row : RowsAt U ((S₁.first:Int)-(S.first+headAt x:Nat))
      ((S.sample J E (x++t)).notice key).row ((S₁.sample J E t).notice 0).row) :
    (S₁.poll J E t).Wins 0 := by
  obtain ⟨u₀,u₁⟩ := old.retirement u
  apply Booklet.Relay.confirmed (x:=x.length) _ old.signal old.checks
  refine ⟨u₀,u₁,List.length_append,?_,hear,by rw [life];exact old.width,?_,?_⟩
  · intro y
    change E.beat S.past (x++t) (x.length+(y+1)-1)+E.beat S₁.past t 0=
      E.beat S₁.past t (y+1-1)+E.beat S.past (x++t) (x.length+1-1)
    rw [←Nat.add_assoc,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact flow.clock E _
  · intro y heard
    obtain ⟨z,kind,col⟩ := flow.signs ok y heard
    exact ⟨z,kind,(same_signed row col).mp⟩
  rw [show (S.sample J E (x++t)).request key=_ from
    Dispatching.charge (A:=Capsule.still _) old.applied,
    show (S₁.sample J E t).request 0=_ from Dispatching.charge (A:=Capsule.still _) paid]
  simp [Shots.report,mode,gen]

end VFlow


end Dossier
end
end GSH.Mixed.Cold

