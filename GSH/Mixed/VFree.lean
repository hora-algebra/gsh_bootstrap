module

public import GSH.Mixed.VLink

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

theorem VSlot.clean_visit
    (h₀ : VSlot J E v q S w x a₀) (fin : F.Final) (hv : Listed V) :
    CleanVisit J E v q := by
  intro S₁ w' y k
  obtain ⟨rfl,rfl⟩ := h₀.waiting.same fin hv k.waiting
  exact h₀.clear

theorem VSlot.far
    (h₀ : VSlot J E v q S w x a₀) (op : Operating J E)
    (cost : 100*(vWindow E+1)≤p.L.d)
    (past : l₀≤a₀) :
    (F.line (erase v)).clock s.δ l₀+1002*s.δ+100*(p.hist*s.δ) ≤
      (F.line (erase v)).clock s.δ q := by
  have x := (F.line (erase v)).ordered s.δ past
  have y := h₀.charge
  have z : (1002+100*p.hist)≤p.L.d := by
    have := op.reserve
    unfold vWindow vGap at cost
    omega
  have enough := Nat.mul_le_mul_right s.δ z
  rw [Nat.add_mul,Nat.mul_assoc] at enough
  omega

def emptyV (action : HAction p M V) (name : VName p) : LowPlan p M V :=
  ⟨some name,action.history,none⟩

theorem emptyV_advance (rank : name.rank.isSome) (skip : action.post.install=false) :
    S.advance F (x++t) x.length (.low (emptyV action name) 0 (emptyV action name).goal)=
      S.highAdvance F action 0 0 x t := by
  obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp rank
  simp only [emptyV,highAdvance,LowPlan.goal,VName.goal,e,advance,install,Pay.Receipt.install,Mandate.next,
    Mandate.command,Mandate.order,Mandate.installation,skip,Mandate.mode,Pay.Mode.permit]
  rfl


end Dossier
end
end GSH.Mixed.Cold

