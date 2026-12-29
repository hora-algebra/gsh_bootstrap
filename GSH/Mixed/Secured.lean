module

public import GSH.Mixed.BusyAgain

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

/-- A number of complete ordinary visits sufficient to settle
all decisions about earlier issues at a chosen checkpoint. -/
def backup (E : Ledger F) :=
  duration p+E.times.terminal+23+2*E.radius+E.pilot.lag

theorem Busy.transfer (fin : F.Final) (hv : Listed V) (a : Busy J E S t m)
    (h : Arrived J E S t) (k : Arrived J E S t')
    (same : CommonSite F S.first (S.script t) (S.script t') N)
    (room : E.beat S.past t m+backup E<block (F.changed (S.script t)) N) :
    Busy J E S t' m := by
  obtain ⟨i,j,d,p,l,k₀,e⟩ := a.before (N:=N)
    (by unfold backup at room;omega) same.same.lengths.1
  obtain ⟨b,due⟩ := p.early fin hv h k same.same k₀ (Nat.le_of_lt e)
  exact ⟨i,j,b,due,l⟩

theorem Clear.transfer (a : Clear E S t m)
    (same : CommonSite F S.first (S.script t) (S.script t') N)
    (room : m+backup E<block (F.changed (S.script t)) N) :
    Clear E S t' m := by
  rintro sign ⟨l,r,h,e,yes,lt,close,role⟩
  rw [same.same_block (Nat.le_refl _)] at room
  unfold backup at room

  have late := same.symm.resolved h e (by omega)
  have early := same.symm.owns h e (by omega)
  refine a sign ⟨l,r,early,e,same.symm.qualifies e (by omega) (by omega) yes,?_,?_,role⟩
  · rwa [same.same_block (Nat.le_trans h.order (Nat.le_of_lt late))]
  rwa [same.same_block (Nat.le_of_lt late)]

end Dossier
end
end GSH.Mixed.Cold

