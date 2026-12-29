module

public import GSH.Mixed.VExtended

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

theorem Prepared.revised
    (h₀ : Prepared J E S x (rest v q) a₀ q name row f key h d₀ slot o e)
    (fin : F.Final) (hv : Listed V)
    (loc : Located J E v q S w x) (seg : Segment L t)
    (same : erase v=t ∨ Inward F (erase v) t q (preserve E)) :
    ∃ v' w', erase v'=t ∧ prior v q=prior v' q ∧ Located J E v' q S w' x ∧
      Prepared J E S x (rest v' q) a₀ q name row f key h d₀ slot o e := by
  rcases same with rfl|⟨n,past,before,left,right,site,_,far⟩
  · exact ⟨v,w,rfl,rfl,loc,h₀⟩
  obtain ⟨v',e,rfl⟩ := Entire.exists J E seg
  rw [preserve,Nat.mul_assoc] at far
  have shared := past.shorter (Nat.le_of_lt before)
  obtain ⟨w',k⟩ := loc.again fin hv e shared (Nat.lt_trans before right)
  exact ⟨v',w',rfl,past_cut shared,k,h₀.renew fin hv loc k
    (loc.common k past ⟨left,site⟩ right) before far⟩

theorem Prepared.uniform
    (h₀ : Prepared J E S x (rest v q) (headAt l+Tape.prospect s k t₀) q name row f key h d₀ slot o e)
    (setup : VSetup J E read m) (text : erase v=l++t₀)
    (old : VSlot J E v q S w x (headAt l+Tape.prospect s k t₀))
    (address : VAddress F l t₀ k q m name) :
    VUniform J E read l t₀ k q m name (via name row f) z₁ (vAmount read l v q z₁) := by
  refine ⟨rfl,address,?_⟩
  intro t' seg k' same _
  rw [←text] at k'
  have shifted := k'.imp_left (fun e => text.trans (congrArg (fun b => l++b) e))
  obtain ⟨v',w',text',prefix₀,mate,hold⟩ :=
    h₀.revised setup.fin setup.listed old.toLocated seg shifted
  rw [←same] at hold
  have early : headAt l<q := by have := address.early;omega
  have far : (F.line (erase v)).clock s.δ (headAt l)+1002*s.δ≤(F.line (erase v)).clock s.δ q :=
    Nat.le_trans (Nat.le_add_right ..) (old.far setup.op setup.cost (Nat.le_add_right ..))
  have e := VAddress.charge old.phase.entire.segment.1 shifted seg.1 early far
  rw [←text'] at e
  exact (hold.gives setup.op mate e).writes read setup.test setup.cover setup.op.laws mate
    text' early rfl (vAmount.eq prefix₀)


end Dossier
end
end GSH.Mixed.Cold

