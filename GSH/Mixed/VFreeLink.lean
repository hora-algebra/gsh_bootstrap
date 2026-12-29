module

public import GSH.Mixed.VFree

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

theorem VAddress.charge
    (initial : WellFormed L (erase v))
    (same : erase v=l++t' ∨ Inward F (erase v) (l++t') q (preserve E))
    (new : WellFormed L (l++t'))
    (after : headAt l<q) {b₀ : Nat}
    (far : (F.line (erase v)).clock s.δ (headAt l)+b₀ ≤ (F.line (erase v)).clock s.δ q) :
    (F.line (l++t')).clock s.δ (headAt l)+b₀ ≤ (F.line (l++t')).clock s.δ q := by
  rcases same with e|⟨N,past,lt,old,right,site,_⟩
  · rw [←e];exact far
  have shared : (F.line (erase v)).Exposed (F.line (l++t')) N :=
    Timeline.exposed (A:=F.actual _ initial) (B:=F.actual _ new)
      (P:=F.P) (o:=F.o _) (o':=F.o _) past old right rfl rfl site
  rw [←shared.clock site (show headAt l≤N by omega),←shared.clock site (show q≤N by omega)]
  exact far

theorem FreeSeat.serve
    (a₀ : FreeSeat J E v q S w x i j action) (op : Operating J E)
    (rank : name.rank.isSome)
    (far : (F.line (erase v)).clock s.δ (headAt l)+1002*s.δ+100*(p.hist*s.δ)≤
      (F.line (erase v)).clock s.δ q) :
    VLink J E v l t k q (emptyV action name) S x := by
  intro right S₁ y both z
  have e := a₀.transfer both.cut both.late both.before both.position far 0 0 op.typed op.equipped
    op.weak op.size.long op.laws op.safe op.reserve T.zero
  rw [resume,e,op.laws.onto.transport,emptyV_advance rank a₀.noPost,←value_shift J E op.laws,T.origin]


end Dossier
end
end GSH.Mixed.Cold

