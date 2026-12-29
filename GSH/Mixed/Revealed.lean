module

public import GSH.Mixed.Refreshed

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

theorem OrbitSeat.revealed (h : OrbitSeat F S t r age letter price)
    (common : CommonSite F S.first (S.script t) (S.script t') S.first) :
    OrbitSeat F S t' r age letter price := by
  obtain ⟨pos,k⟩ := h.issued
  refine ⟨common.second,h.check,h.inside,⟨pos,common.post_exact h.inside k⟩,?_,
    (common.same_visit (Nat.le_refl _)).mp h.visits,?_,?_,h.hold⟩
  · intro i early
    rw [script,attach,full]
    exact fun d => h.intact _ early (by rw [script,attach,full]; exact d)
  · rw [←common.same_block h.inside,←common.same_block (Nat.le_refl _)];exact h.length
  rw [←common.same_newer];exact h.cache

theorem FreeSeat.revealed (fin : F.Final) (hv : Listed V)
    (h : FreeSeat J E v q S w x i j action)
    (e : Located J E v' q S w' x)
    (common : CommonSite F S.first (S.script (x++rest v q)) (S.script (x++rest v' q)) N)
    (margin : block (F.changed (S.script (x++rest v q))) q+backup E<
               block (F.changed (S.script (x++rest v q))) N) :
    FreeSeat J E v' q S w' x i j action := by

  have atQ := h.route.right.last
  have early := Nat.le_of_lt (CommonSite.is_after (F:=F)
    (w:=S.script (x++rest v q)) (i:=q) (q:=N) (by omega))
  have seen := common.through_visit atQ early
  have shown : (F.line (erase v)).Exposed (F.line (erase v')) q := by
    rw [h.phase.word,e.phase.word];exact seen.raw
  refine ⟨e,?_,?_,h.noPost,seen.capture_again atQ h.after h.forecast,
    h.route.exposed shown seen.now,fun r l => (h.ranks r l).transfer shown⟩
  · intro b
    apply h.free (b.transfer fin hv e.phase.reached h.phase.reached common.symm ?_)
    rw [beat_read E common.second,e.stamp,←common.same_block early,
      ←common.same_block (Nat.le_refl _)]
    exact margin
  rw [←common.same_block early]
  exact h.clean.transfer common margin

end Dossier
end
end GSH.Mixed.Cold

