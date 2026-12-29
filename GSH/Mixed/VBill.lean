module

public import GSH.Mixed.VContinue

@[expose] public section

/-! An accepted order, before transfer. Its first counting site
and residual are measured on the ordinary line after the last change. -/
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


structure Bill (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d)
    (key h : Nat) (d : Bid p M V) (slot : Nat) (o : Ticket p M V) (e : Nat) : Prop
    extends Saved J E S x t key h d where
  drawn : (J.pages E S.past S.start).draw (x++t) key slot=some o
  moves : F.Travel S.past (x++t) slot (x.length+h) o
  paid : d=Almanac.payoff (T:=T) (x++t) slot (x.length+h) o
  earlier : slot≤x.length
  start : Attend (F.changed (S.script (x++t))) (S.position (x++t) slot)
  finish : Attend (F.changed (S.script (x++t))) (S.position (x++t) x.length)
  elapsed : (F.line (erase (S.script (x++t)))).chart.step (S.position (x++t) slot) e=
    S.position (x++t) x.length
  past : (x=[] ∧ key=0) ∨ p.L.R≤e
  after : d.plan.mode≠Pay.Mode.terminalV →
    S.position (x++t) x.length<S.position (x++t) (x.length+h) ∧
    Reserved (F.line (erase (S.script (x++t)))) s.δ p.L.k
      (S.position (x++t) x.length) (S.position (x++t) (x.length+h)) e

def resend (T : Action α M V)
    (x : Incidence.Program α M V D₀ b Aux g.d) (slot : Nat)
    (price : M → V) (m : M) := price (T.mul (Tape.prod T (x.drop slot)) m)

def repriced (T : Action α M V)
    (x : Incidence.Program α M V D₀ b Aux g.d) (slot : Nat)
    (o : Ticket p M V) (e : Nat) : Ticket p M V :=
  ⟨reduced e o.plan,resend T x slot o.price⟩

def surrogate (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d) :=
  { S with past:=attach S.past x }

namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan


theorem plan : d₀.plan=o.plan := by rw [loan.paid];rfl

theorem amount (laws : Laws T) :
    d₀.amount=(repriced T x slot o e).price (Tape.prod T (t.take h)) := by
  have cut := loan.earlier
  rw [loan.paid]
  change o.price (Tape.prod T (((x++t).take (x.length+h)).drop slot))=_
  rw [List.take_append,List.take_of_length_le (Nat.le_add_right x.length h),Nat.add_sub_cancel_left,
    List.drop_append,Nat.sub_eq_zero_of_le cut,List.drop_zero,Tape.prod_append laws]
  rfl

theorem passage : Passage F S x (surrogate S x) t := by
  refine ⟨loan.moves.1,loan.quiet,loan.cut,?_⟩
  have eq : (surrogate S x).script t=S.script (x++t) := attach_again _ _ _
  have first : (surrogate S x).first=S.position (x++t) x.length := by
    rw [position,Journal.cut,first,surrogate,length_at]
  rw [eq,first]
  exact ⟨rfl,.inr ⟨loan.finish,loan.finish⟩,fun _ _ => Iff.rfl⟩

theorem span : OrdinalSpan (F.line (erase (S.script (x++t)))) s.δ s.g
    (S.position (x++t) slot) (S.position (x++t) x.length) e :=
  ⟨F.measured _ loan.moves.1,loan.elapsed,loan.finish.alive⟩

end Bill

end Dossier
end
end GSH.Mixed.Cold

