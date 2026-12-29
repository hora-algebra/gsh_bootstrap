module

public import GSH.Mixed.OrdinaryHit

@[expose] public section

/-!
Through the same prefix, a single ordinary appointment has the
same instruction, arrival and payment. A second ending earlier
than the observed cut cannot hide a site in the hard void.
-/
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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Almanac Hot
variable {K Y J : Type} {E : Ledger F}

namespace Edition
variable {u t x y z' : Incidence.Program α M V D₀ b Aux g.d}
    {l : Y} {d₀ : Bid p M V} {r₀ : Hot.Entry p.L K Y}
    {W : Edition E K Y J}

namespace Ordinary
variable (a₀ : W.Ordinary l x y i d₀) (h : W.Sound)
  (e : Crossing F (W.prior l) x y z')
include a₀ h e in
theorem same : W.send l (x++y) i=W.send l (x++z') i := by
  have a' := a₀.moved h e
  have valid : Shots.ready F (W.prior l) W.delay (x++y) i x.length d₀ :=
    .inr a₀.due
  have valid' : Shots.ready F (W.prior l) W.delay (x++z') i x.length d₀ :=
    .inr a'.due
  have eq := h.stable l (d:=d₀) e (a₀.launch.placed a₀.normal).1
  rw [W.sent a₀.launch,W.sent a'.launch]
  simp only [Shots.report,valid,valid',eq]

include a₀ e in
theorem notice :
    (W.agenda.poll l (x++y)).Notice (W.agenda.poll l (x++z')) E.times x.length :=
  by
    have v := E.announcement e (a₀.launch.placed a₀.normal).1 (W.held l)
      (W.send l (x++y)) (W.send l (x++z')) (W.balance l (x++y)) (W.balance l (x++z'))
    exact ⟨v.equality,v.starts,v.last,v.first⟩

include a₀ h e

theorem next (v : W.pointAt l (x++y) i x.length) (clear : seals x=0) :
    W.pointAt l (x++z') i x.length := by
  let B := W.agenda.poll l (x++y)
  let G := W.agenda.poll l (x++z')
  have k := a₀.notice e
  have t := a₀.same h e
  have command := congrArg Request.order t
  change (B.request i).order=(G.request i).order at command
  have old := (B.listed E.times U v)
  have worn : i=0 ∨ B.clock i+E.times.delay≤B.clock (x.length+1) := by
    rcases a₀.age with c|d
    · exact .inl c
    exact .inr (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) d)
  have agree := k.last i old worn
  have present : (G.notice i).present := by
    have same : (B.notice i).present=(G.notice i).present :=
      congrArg (fun x => x.2.1) agree.2.2.1
    rw [←same]
    exact v.1.1
  have n := a₀.moved h e
  have pos : (G.request i).pos=x.length := by
    change (W.send l (x++z') i).pos=_
    rw [W.sent n.launch];rfl
  have raw : (W.send l (x++z') i).valid := by
    rw [←t]
    exact v.1.2.1.1
  have b : (G.request i).valid := by
    have age : Hot.Register.Immutable W.agenda.target (G.request i).order := by
      rw [←command]
      exact v.1.2.1.2.2
    refine ⟨raw,?_,age⟩
    have no : ¬ ((W.agenda.build l (x++z')).page W.agenda.times W.agenda.table).ends i := by
      change ¬ (W.tag l (x++z') i).order.command.mode=Pay.Mode.terminalV
      rw [W.mode n.launch]
      exact n.normal
    unfold Page.legal
    rw [ite_eq_right no]
    change 0<(G.request i).pos ∧ (G.request i).pos≤_ ∧ seals ((x++z').take (G.request i).pos)=0
    have u : 0<(B.request i).pos := (W.agenda.placed _ _ i v.1).1
    have f : (B.request i).pos=x.length := v.2
    rw [pos,List.take_left,List.length_append]
    exact ⟨by omega,by omega,clear⟩
  refine ⟨⟨present,b,(G.precise E.times U i).mpr ?_⟩,pos⟩
  have f : (B.request i).pos=x.length := v.2
  have prior := (B.precise E.times U i).mp v.1.2.2
  rw [f] at prior
  have last : (B.notice i).last=(G.notice i).last := agree.1
  have d : (G.request i).terminal=false := n.terminal
  rw [pos,←last,d]
  refine ⟨prior.1,?_,?_,by simp⟩
  · change x.length ≤ (x++z').length
    simp
  intro l
  have first : B.clock i=G.clock i := (k.starts _ old).1
  have current : B.clock (x.length+1)=G.clock (x.length+1) := k.equality
  rw [←first,←current]
  have r := G.visit.mp l
  exact prior.2.2.1 (B.visit.mpr ⟨r.1,fun v => r.2 ((k.starts _ old).2.mp v)⟩)

end Ordinary
end Edition
end
end GSH.Mixed.Cold
