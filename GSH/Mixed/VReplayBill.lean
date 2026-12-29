module

public import GSH.Mixed.VIdentical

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

theorem replay (fin : F.Final) (hv : Listed V)
    (changed : Arrived J E S (x++t'))
    (common : CommonSite F S.first (S.script (x++t)) (S.script (x++t')) N)
    (ord : d₀.plan.mode≠Pay.Mode.terminalV)
    (before : S.position (x++t) (x.length+h)≤N) :
    S.position (x++t) (x.length+h)=S.position (x++t') (x.length+h) ∧
      Bill J E S x t' key h d₀ slot o e := by
  have after := loan.after ord
  have lo := Nat.le_trans (Nat.le_of_lt after.1) before
  have le := Nat.le_trans (point_order S.past (x++t) loan.earlier) lo
  have a := loan.won.1.ordinary ord
  have take := (local_cut common.same a.1 a.2.1 before).1
  have pos : S.position (x++t) (x.length+h)=S.position (x++t') (x.length+h) := by
    rw [position,point,gap,take];rfl
  obtain ⟨draw,moves,paid⟩ := copy_charge common loan.drawn loan.moves
    (loan.plan ▸ ord) (loan.won.1.waited.resolve_left ord) before
  have price := loan.paid.trans paid
  obtain ⟨d,new⟩ := loan.won.early fin hv loan.arrived changed common.same ord before
  obtain rfl := (new.1.applied.eq ⟨_,_,draw,moves,price.symm⟩).2
  refine ⟨pos,⟨new,loan.common_beat common lo,loan.cut,loan.quiet,changed⟩,
    draw,moves,price,loan.earlier,?_,?_,loan.common_elapsed common lo,loan.past,?_⟩
  · rw [position,point_common S.past loan.earlier t' t]
    exact (common.same_visit le).mp loan.start
  · rw [position,point_common S.past (Nat.le_refl x.length) t' t]
    exact (common.same_visit lo).mp loan.finish
  intro _
  rw [←pos,show S.position (x++t') x.length=S.position (x++t) x.length from
    point_common S.past (Nat.le_refl _) _ _]
  unfold Reserved
  rw [←common.cost before,←common.cost lo]
  exact after

end Bill

end Dossier
end
end GSH.Mixed.Cold

