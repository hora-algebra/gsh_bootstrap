module

public import GSH.Mixed.Further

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
    {w' v' : Journal α M (Record D₀ M V b Aux) g.d}
    {N r₁ r₂ : Nat}

namespace Checkpoint
variable (h : Checkpoint J E v q S w x post action)
include h

theorem attends :
    Attend (F.changed (S.script (x++rest v q))) q := by
  cases post with
  | none =>
    obtain ⟨_,_,z⟩ := h.body
    exact z.route.right.last
  | some r =>
    obtain ⟨rfl,first,_,_,_,z,_⟩ := h.body
    simpa only [first,List.nil_append] using z.visits

theorem renew (fin : F.Final) (hv : Listed V)
    (e : Entire J E v') (same : SamePast (erase v) (erase v') N)
    (before : q<N)
    (atN : Alive (F.line (erase v)) N) (live : N<(F.line (erase v')).bound)
    (long : (F.line (erase v)).clock s.δ q+100*((backup E+1)*s.δ)<
      (F.line (erase v)).clock s.δ N) :
    ∃ w', Checkpoint J E v' q S w' x post action := by
  have lt := Nat.le_of_lt before
  obtain ⟨w',k⟩ := h.again fin hv e (same.shorter lt) (Nat.lt_trans before live)
  have g := h.common k same atN live
  refine ⟨w',k,?_⟩
  have atQ := h.attends
  cases post with
  | none =>
    obtain ⟨i,j,z⟩ := h.body
    rw [h.phase.word] at long
    exact ⟨i,j,z.revealed fin hv k g (g.pending.further g.first h.after atQ g.here.1 long)⟩

  | some r =>
    obtain ⟨rfl,eq,m,v₁,price,z,k⟩ := h.body
    refine ⟨rfl,eq,_,_,_,z.revealed ?_,k⟩
    exact g.through_visit (i:=S.first) (eq.symm ▸ atQ) (Nat.le_trans (Nat.le_of_eq eq) lt)

end Checkpoint

end Dossier
end
end GSH.Mixed.Cold

