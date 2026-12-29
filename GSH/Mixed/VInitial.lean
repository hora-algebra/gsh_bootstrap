module

public import GSH.Mixed.VFreeLink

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

/-- Scale and reader assumptions for the low destination theorem. -/
structure VSetup (J : Dispatching F) (E : Ledger F)
    (read : ((J.press E A phi).agenda.queries L).Reader) (m : Nat) : Prop where
  op : Operating J E
  fin : F.Final
  listed : Listed V
  test : ((J.press E A phi).agenda.queries L).Tests
  cover : Covered J E A
  ranks : Ranks p s.δ s.g
  enough : 100*(m+3)+3000<p.L.d
  cost : 100*(vWindow E+1)≤p.L.d

def Service (J : Dispatching F) (E : Ledger F)
    (read : ((J.press E A phi).agenda.queries L).Reader)
    (l t : Incidence.Program α M V D₀ b Aux g.d)
    (k q m : Nat) :=
  ∀ z₀ : V, ∃ (π : LowPlan p M V) (name : VName p) (z : V),
    VUniform J E read l t k q m name π z₀ z

theorem VSlot.free
    (u : VSlot J E v q S w x (headAt l+Tape.prospect s k t))
    (setup : VSetup J E read m)
    (text : erase v=l++t) (free : ¬Busy J E S (x++rest v q) x.length) :
    Service J E read l t k q m := by
  obtain ⟨i,j,a,z⟩ := u.nominate setup.op.safe setup.op.size setup.op.reserve u.visit u.recent
    free (u.clean_visit setup.fin setup.listed)
  obtain ⟨name,rank,send⟩ := (u.range text rfl).general setup.ranks setup.enough
  have loc : Checkpoint J E v q S w x none a := ⟨u.toLocated,i,j,z⟩
  intro val
  refine ⟨emptyV a name,name,vAmount read l v q val,rfl,send,?_⟩
  intro t' seg k' _ _
  rw [←text] at k'
  have k' := k'.imp_left (fun e => text.trans (congrArg (fun b => l++b) e))
  obtain ⟨v',w',_,text',prefix₀,mate⟩ := loc.retain setup.fin setup.listed seg k'
  obtain ⟨i',j',z'⟩ := mate.body
  have early : headAt l<q := by have := send.early;omega
  have far := u.far setup.op setup.cost (Nat.le_add_right ..)
  rw [Nat.add_assoc] at far
  have y := VAddress.charge u.phase.entire.segment.1 k' seg.1 early far
  rw [←text',←Nat.add_assoc] at y
  exact (z'.serve setup.op rank y).writes read setup.test setup.cover setup.op.laws mate.toLocated
    text' early rfl (vAmount.eq prefix₀)


end Dossier
end
end GSH.Mixed.Cold

