module

public import GSH.Mixed.Reassess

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

/-- The same uncharged prefix can be recognized under any
legal change of the unseen suffix. -/
theorem Located.again (fin : F.Final) (hv : Listed V)
    (h : Located J E v q S w x)
    (e : Entire J E v') (same : SamePast (erase v) (erase v') q)
    (live : q<(F.changed v').bound) : ∃ w', Located J E v' q S w' x := by
  have eq : prior v q=prior v' q := past_cut same
  have waiting := h.waiting
  rw [eq] at waiting
  have clear : seals (prior v' q)=0 := (FirstGap.valid (e.within live)).clear e.segment.2
  have u := waiting.revise fin hv
    (show Segment L (prior v' q++rest v' q) by rw [prior_rest];exact e.segment) clear
  obtain ⟨w',k⟩ := e.entered u.arrived
    (by rw [←List.append_assoc,u.place,prior_rest])
  exact ⟨_,k,u,live⟩

theorem Located.common (h : Located J E v q S w x) (e : Located J E v' q S w' x)
    (same : SamePast (erase v) (erase v') N)
    (atN : Alive (F.line (erase v)) N) (live : N<(F.line (erase v')).bound) :
    CommonSite F S.first (S.script (x++rest v q)) (S.script (x++rest v' q)) N := by
  rw [h.phase.word,e.phase.word] at same

  rw [h.phase.word] at atN
  rw [e.phase.word] at live
  exact ⟨h.phase.reached.valid,e.phase.reached.valid,same,
    fun _ _ => by rw [script,script,attach,attach,full,full],atN,live,
    Cold.Pending.clear _ _,Cold.Pending.clear _ _⟩

end Dossier
end
end GSH.Mixed.Cold

