module

public import GSH.Mixed.VAfter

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

def recoverV (S : RegisterState α M V D₀ b Aux g.d) (name : VName p) (age : Age p)
    (price : M → V) : LowPlan p M V :=
  ⟨some name,S.start.past,some (.inl ⟨age,true,price⟩)⟩

theorem OrbitSeat.serve
    (e : OrbitSeat F S (rest v q) r age letter price)
    (h₀ : Located J E v q S w [])
    (op : Operating J E) (after : headAt l+Tape.prospect s k t<r)
    (rank : name.rank=none) (enough : age.val<name.count.val) :
    VLink J E v l t k q (recoverV S name age price) S [] := by
  let π := recoverV S name age price
  have endorsed : Endorsed S age price (.low π 0 π.goal) := by
    refine ⟨rfl,rfl,.inr ⟨name.count.val,?_,enough⟩⟩
    simp [π,recoverV,Mandate.mode,LowPlan.goal,VName.goal,rank]
  have reading : erase v=erase (S.script (rest v q)) := h₀.phase.word
  have past : S.first=q := h₀.stamp
  intro right S₁ y both z
  obtain ⟨place,u⟩ := e.issued
  rw [←reading,both.text] at u
  have low := both.deep after (Almanac.post_valid u).2.2.1
  have late := both.late
  rw [reading] at late
  obtain ⟨_,_,_,join⟩ := e.joined (E:=E) endorsed late both.before low
    (by rw [past];exact both.position) op.long
  have k : T.act z (Tape.prod T ([] : Incidence.Program α M V D₀ b Aux g.d))=z := T.id _
  have a := follows S J E [] (rest v q) op.laws z
  rw [k] at a
  exact a.trans (join.value op.equipped z)


end Dossier
end
end GSH.Mixed.Cold

