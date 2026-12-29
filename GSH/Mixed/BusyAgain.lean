module

public import GSH.Mixed.SameCut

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

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}

variable {action : HAction p M V} {post : Option Nat}
    {live : 0<count (F.changed v)} {history : Nat → Nat → Option Nat}

variable {y' z' : Incidence.Program α M V D₀ b Aux g.d}
    {w' : Journal α M (Record D₀ M V b Aux) g.d}
    {N r₁ r₂ : Nat}

theorem Due.early (fin : F.Final) (hv : Listed V) (h : Arrived J E S t)
    (k : Arrived J E S t') (d : S.Due J E t i j d₀)
    (same : SamePast (erase (S.script t)) (erase (S.script t')) N)
    (ord : d₀.plan.mode≠Pay.Mode.terminalV)
    (before : S.position t j≤N) : ∃ e, S.Due J E t' i j e := by
  have a := d.1.ordinary ord
  obtain ⟨eq,_⟩ := local_cut same a.1 a.2.1 before
  have left : t.take j++t.drop j=t := List.take_append_drop ..
  have right : t.take j++t'.drop j=t' := by rw [eq,List.take_append_drop]
  have r := Arrived.equal_order fin hv (x:=t.take j) (y:=t.drop j) (y':=t'.drop j)
    (S:=S) (d₀:=d₀) (by rw [left];exact h) (by rw [right];exact k)
    (by rw [left,List.length_take,Nat.min_eq_left a.1.1];exact d)
  rw [right,List.length_take,Nat.min_eq_left a.1.1] at r
  exact r

theorem position_last (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) :
    S.position t t.length=headAt (erase (S.script t)) := by
  rw [script,attach,erase_add,returns,head_advance,erase_head,position,point,gap.at_last]

theorem Busy.before (a : Busy J E S t m)
    (room : E.beat S.past t m+duration p+E.times.terminal<
      block (F.changed (S.script t)) N)
    (bound : N≤headAt (erase (S.script t))) :
    ∃ i j d, S.Due J E t i j d ∧ i≤m ∧ d.plan.mode≠Pay.Mode.terminalV ∧
      S.position t j<N := by
  obtain ⟨i,j,d,f,low⟩ := a
  have now := E.steady S.past t (show i-1≤m by omega)
  have ne : d.plan.mode≠Pay.Mode.terminalV := by
    intro last
    have cap := f.1.terminal_cap last
    have step : block (F.changed (S.script t)) N≤
        block (F.changed (S.script t)) (S.position t t.length) :=
      (F.changed (S.script t)).label_mono ((position_last S t).symm ▸ bound)
    rw [beat_read E f.1.valid] at cap
    unfold block at *
    omega
  refine ⟨_,_,_,f,low,ne,?_⟩
  have cap := f.1.duration ne
  rw [beat_read E f.1.valid] at cap
  exact Nat.lt_of_not_ge (fun late => by
    have h : block (F.changed (S.script t)) N≤block (F.changed (S.script t)) (S.position t j) :=
      (F.changed (S.script t)).label_mono late
    omega)

end Dossier
end
end GSH.Mixed.Cold

