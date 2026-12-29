module

public import GSH.Mixed.VReplay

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

theorem alive_before
    (common : CommonSite F S.first (S.script (x++t)) (S.script (x++t')) N)
    (room : E.beat S.past (x++t) x.length+backup E<block (F.changed (S.script (x++t))) N) :
    d₀.plan.mode≠Pay.Mode.terminalV ∧ S.position (x++t) (x.length+h)<N := by
  have u : Busy J E S (x++t) x.length := ⟨_,_,_,loan.won,loan.before⟩
  obtain ⟨i,j,d,h₀,_,a,b⟩ := u.before (N:=N)
    (by unfold backup at room;omega) common.same.lengths.1
  obtain ⟨rfl,rfl,rfl⟩ := loan.won.unique h₀
  exact ⟨a,b⟩

theorem transfer_row
    (common : CommonSite F S.first (S.script (x++t)) (S.script (x++t')) N)
    (ord : d₀.plan.mode≠Pay.Mode.terminalV)
    (before : S.position (x++t) (x.length+h)≤N) :
    inkRow J E S x t key=inkRow J E S x t' key := by
  have le := loan.before
  have yes := loan.won.1.waited.resolve_left ord
  unfold inkRow
  cases key with
  | zero => rfl
  | succ k =>
    have lo : k≤x.length := by omega
    have later := yes.resolve_left (Nat.succ_ne_zero k)
    rw [Nat.add_sub_cancel] at later
    have step : block (F.changed (S.script (x++t))) (S.position (x++t) (x.length+h))≤
        block (F.changed (S.script (x++t))) N := Line.label_mono _ before
    have m := (E.agree_message common (bounds S.past (x++t) k).1
      (by unfold position at step;simp only [script] at step ⊢;omega)).1
    rw [point_common S.past lo t t'] at m
    change vMark (E.signal S.past (x++t) k).row _=vMark (E.signal S.past (x++t') k).row _
    simp only [Ledger.signal,FirstGap.crossing lo t t',point_common S.past lo t t']
    simp only [script] at m
    rw [m]


end Bill

end Dossier
end
end GSH.Mixed.Cold

