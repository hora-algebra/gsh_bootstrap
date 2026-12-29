module

public import GSH.Mixed.VRecall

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

theorem VSlot.carry
    (u : VSlot J E v q S w [] (headAt l+Tape.prospect s k t))
    (setup : VSetup J E read m) (text : erase v=l++t)
    (threshold : (F.line (l++t)).chart.step (headAt l+Tape.prospect s k t) p.L.d<F.stop (l++t))
    (due : S.Due J E (rest v q) 0 j d₀)
    (held : S.start.owner=some (Parent p age letter price)) :
    Service J E read l t k q m := by
  obtain ⟨r,e,_⟩ := u.phase.assigned u.phase.entire held
  rw [List.nil_append] at e
  have phase : erase v=erase (S.script (rest v q)) := u.phase.word
  have first : S.first=q := u.stamp
  have limit := (u.due due (by simp)).1
  rw [vCap,phase] at limit
  have end₀ : (F.line (erase (S.script (rest v q)))).chart.step
      (headAt l+Tape.prospect s k t) p.L.d<(F.line (erase (S.script (rest v q)))).bound := by
    rw [←phase,text]
    exact threshold
  have late := e.after due end₀ limit
  obtain ⟨place,h₁⟩ := e.issued
  have z := (Almanac.post_valid h₁).2.2.1
  have path := e.raw
  rw [←phase,text] at z
  rw [←phase,text,first] at path
  obtain ⟨name,rank,n,a⟩ := (u.range text rfl).posted setup.enough late
    (first ▸ e.earlier) z path
  have loc : Checkpoint J E v q S w [] (some r) ⟨S.start.past,⟨age,true,price⟩⟩ :=
    ⟨u.toLocated,rfl,first,age,letter,price,e,rfl⟩
  intro val
  refine ⟨recoverV S name age price,name,vAmount read l v q val,rfl,a,?_⟩
  intro t' seg k' pr _
  rw [←text] at k'
  have k' := k'.imp_left (fun e => text.trans (congrArg (fun b => l++b) e))
  obtain ⟨v',w',_,text',prefix₀,mate⟩ := loc.retain setup.fin setup.listed seg k'
  obtain ⟨_,_,age',letter',price',seat,e⟩ := mate.body
  obtain ⟨rfl,rfl⟩ : age=age' ∧ price=price' :=
    ⟨congrArg (fun a => a.post.age) e,congrArg (fun a => a.post.b) e⟩
  have early : headAt l<q := by have := a.early;omega
  have later : headAt l+Tape.prospect s k t'<r := by rw [pr];exact late
  exact (seat.serve mate.toLocated setup.op later rank n).writes read setup.test setup.cover
    setup.op.laws mate.toLocated text' early rfl (vAmount.eq prefix₀)


end Dossier
end
end GSH.Mixed.Cold

