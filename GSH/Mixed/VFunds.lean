module

public import GSH.Mixed.VSaved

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


def changeAt (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d)
    (S₁ : RegisterState α M V D₀ b Aux g.d) :=
  (S₁.first:Int)-(S.first+headAt x:Nat)

theorem placeAt (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d)
    (S₁ : RegisterState α M V D₀ b Aux g.d) (h : Nat)
    (t : Incidence.Program α M V D₀ b Aux g.d) :
    EqAt U (changeAt S x S₁) (S.place (x++t) (x.length+h)) (S₁.place t h) := by
  rw [EqAt,place,place,Int.emod_emod]
  conv => rhs; rw [Int.sub_emod,Int.emod_emod,←Int.sub_emod]
  have k := VFlow.pos (S:=S) (S₁:=S₁) (x:=x) (t:=t) h
  unfold changeAt
  congr 1
  omega

structure VFunds (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d)
    (h : Nat) (d e : Mandate p M V) : Prop where
  same : Together d e
  agree : S₁.aperture F t h e=
    Transport.tape (changeAt S x S₁) (S.aperture F (x++t) (x.length+h) d)

variable {src₀ src₁ : Mandate p M V}
namespace VFunds
variable (v₀ : VFunds F S x S₁ t h src₀ src₁)
include v₀

theorem installed :
    S₁.install F t h src₁=(S.install F (x++t) (x.length+h) src₀).map
      (Transport.child (changeAt S x S₁)) := by
  rw [install,install,v₀.agree,←v₀.same.command,Transport.install (placeAt ..)]

theorem renew :
    (S.advance F (x++t) (x.length+h) src₀).start=(S₁.advance F t h src₁).start := by
  dsimp only [advance]
  rw [v₀.installed,←v₀.same.next,Transport.next (placeAt ..)]

theorem roll :
    let u := S.advance F (x++t) (x.length+h) src₀
    let w := S₁.advance F t h src₁
    w.table=Transport.tape (u.shift w) u.table := by
  have e : (S.advance F (x++t) (x.length+h) src₀).shift (S₁.advance F t h src₁)=
      changeAt S x S₁ := by
    rw [shift,advance_first,advance_first,changeAt]
    have := VFlow.pos (S:=S) (x:=x) (S₁:=S₁) (t:=t) h
    omega
  dsimp only
  rw [e]
  dsimp only [table,advance]
  rw [v₀.installed,v₀.agree,Transport.carry,Transport.reenter]

end VFunds


end Dossier
end
end GSH.Mixed.Cold

