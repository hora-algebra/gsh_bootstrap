module

public import GSH.Mixed.VInitial
public import GSH.Mixed.Geom.RoleProspect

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

theorem VRange.posted
    (a₀ : VRange F l t k q)
    (enough : 100*(m+3)+3000<p.L.d)
    (after : headAt l+Tape.prospect s k t<r) (before : r<q)
    (written : (F.line (l++t)).post r)
    (path : (F.line (l++t)).chart.step r i=q) :
    ∃ name : VName p, name.rank=none ∧ i<name.count.val ∧ VAddress F l t k q m name := by
  obtain ⟨n,leg⟩ := (F.line (l++t)).chart.reaches
    ((F.line (l++t)).must (Nat.lt_trans before a₀.live) written) (Nat.le_of_lt after)
  have positive : 0<n := Nat.pos_of_ne_zero (fun z => by
    subst n
    exact Nat.ne_of_lt after leg)
  have hit : (F.line (l++t)).chart.step (headAt l+Tape.prospect s k t) (n+i)=q := by
    rw [Chart.step_add,leg,path]
  obtain ⟨v,y,count,addr⟩ := a₀.on_orbit enough hit
  exact ⟨v,y,by omega,addr⟩

theorem VCross.deep (h₀ : VCross J E v l right t k q π S y)
    (after : headAt l+Tape.prospect s k t<r)
    (written : (F.line (l++t)).post r) : headAt l+2*s.δ<r := by
  have z := h₀.both.after_prospect (i:=r-headAt l) (by omega)
    (by rw [Nat.add_sub_of_le (by omega : headAt l≤r)];exact written)
  have := F.space.long
  omega


end Dossier
end
end GSH.Mixed.Cold

