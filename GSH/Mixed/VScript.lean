module

public import GSH.Mixed.VHeat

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



namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan


theorem scope_after (op : Operating J E) (gen : o.plan.aim.general) :
    (F.line (erase (S.script (x++t)))).chart.step (S.first+headAt x) p.hist<
      S.position (x++t) (x.length+h) := by
  obtain ⟨safe,r⟩ := loan.ticket op.safe
  have same := safe.compatible
  let a := repriced T x slot o e
  have today : a.plan.aim.general := same.general ▸ gen
  have regular : a.plan.mode≠Pay.Mode.terminalV := by
    rw [Ne,Mandate.terminal r.2.1,Aim.Ends]
    obtain ⟨n,k,b⟩ := general_goal today
    rw [b]
    exact nofun
  obtain ⟨n,k,b⟩ := general_goal today
  have threshold : p.hist≤n := by
    have g : a.plan.aim.target=subtract e o.plan.aim.target := by
      unfold a repriced;cases o.plan <;> rfl
    exact Nat.le_trans op.reserve (safe.general _ _ (g.symm.trans b))
  have tr : a.plan.aim.Moves (F.line (erase (attach (attach S.past x) t))) s.δ
      (point (attach S.past x) t 0) (point (attach S.past x) t h) :=
    (current_moves (t:=t) (bounds _ _ _).1).mp (r.ord regular).2.2
  have z := tr.2.2.1
  rw [b,Journal.start,attach_again,length_at] at z
  rw [loan.passage.pos]
  exact Nat.lt_of_le_of_lt (Chart.order_time _ threshold _) z.2.before

theorem scope (op : Operating J E) (gen : o.plan.aim.general) :
    F.scope p.hist S.past x (t.take h) (t.drop h) := by
  right
  rw [List.append_assoc (erase S.past++x),
    List.take_append_drop,List.append_assoc]
  have z := loan.scope_after op gen
  simp only [script,attach,erase_add,returns,position,point,gap.after,first] at z
  rw [head_advance]
  exact z

theorem history_shift (op : Operating J E) (gen : o.plan.aim.general)
    (flow : VFlow F S x S₁ t i j) :
    ∃ u, (S.advance F (x++t) (x.length+h) d₀.plan).past=attach S.past x++u ∧
      (S₁.advance F t h (reduced e o.plan)).past=S₁.past++u ∧ erase u=t.take h := by
  have ord : d₀.plan.mode≠Pay.Mode.terminalV :=
    loan.won.1.real_target (loan.plan.symm ▸ gen)
  have size : 0<headAt (t.take h) := by
    have := (loan.after ord).1
    rw [position,position,point,point,gap.split,gap.after] at this
    change 0<gap t h;omega
  have good := (loan.ticket op.safe).1.compatible
  have pair : Together d₀.plan (reduced e o.plan) := by rw [loan.plan];exact good
  obtain ⟨u,a,b,z⟩ := loan.passage.entered pair size (fun _ => loan.scope op gen)
  have part : Parted F (attach (attach S.past x) (t.take h++t.drop h))
      (attach S₁.past (t.take h++t.drop h)) i j (headAt (attach S.past x)) (headAt S₁.past) := by
    rw [List.take_append_drop,attach_again,length_at]
    exact flow.rel
  obtain ⟨v,c,d,_⟩ := part.entered (reduced e o.plan)
  have eq : v=u := List.append_cancel_left (c.symm.trans b)
  subst v
  exact ⟨_,a,d,z⟩


end Bill

end Dossier
end
end GSH.Mixed.Cold

