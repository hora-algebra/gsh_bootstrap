module

public import GSH.Mixed.Resumed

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

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}

variable {action : HAction p M V} {post : Option Nat}
    {live : 0<count (F.changed v)} {history : Nat → Nat → Option Nat}

namespace Checkpoint
variable (h : Checkpoint J E v q S w x post action)
include h

theorem resume (op : Operating J E) (k : Arriving F v q S₁ t j l l')
    (target : OnTarget post goal) (z : V) :
    S.resume J E x (rest v q) z=
      (S₁.advance F t j (.high action goal)).value J E (t.drop j) z := by
  rw [Dossier.resume,(h.receive op k target).2 T.zero,op.laws.onto.transport,
    ←k.tail,←value_shift J E op.laws,T.origin]

theorem settle (op : Operating J E) (k : Arriving F v q S₁ (t++y) j l l')
    (target : OnTarget post goal) (paid : S₁.Due J E (t++y) i j d₀)
    (cmd : d₀.plan=.high action goal)
    (le : t.length≤j) (a a' : V) (claim : levy T (y.take (j-t.length)) a' d₀.amount=a) :
    S₁.resume J E t y a'=S.resume J E x (rest v q) a := by
  have ord : d₀.plan.mode≠Pay.Mode.terminalV := by
    rw [cmd];cases goal <;> simp [Mandate.mode]
  rw [paid.resumed op.laws le,ite_eq_right ord,claim,cmd,h.resume op k target]

end Checkpoint

end Dossier
end
end GSH.Mixed.Cold

