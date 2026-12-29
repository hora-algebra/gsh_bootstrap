module

public import GSH.Mixed.Brink
public import GSH.Mixed.Geom.RolePost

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


namespace OrbitSeat
variable (h : OrbitSeat F S t r age letter price)
include h


theorem edge
    (late : Late F (erase (S.script t)) (erase (S₁.script t')) l l')
    (past : S₁.first≤l') (low : l+2*s.δ<r) (atR : r+l'=r'+l) :
    Brink F (S.script t) (S₁.script t') l l' r r' := by
  have x : (r':Int)-r=(l':Int)-l := by omega
  refine ⟨late,atR,Nat.le_of_lt low,fun i => ?_,h.sent,?_,?_⟩
  · rw [x];exact late.readPost (by omega) (by omega)
  · obtain ⟨_,y⟩ := h.issued
    exact occupied (late.postCopy atR low y)
  intro k n
  refine iff_of_false (h.intact _ (by omega)) ?_
  intro y
  rw [script,attach,full] at y
  have : r'+k≤S₁.first := y.bounds.2
  omega

theorem warm
    (e : Brink F (S.script t) v l l' r r') (atQ : S.first+r'=q'+r)
    (long : E.radius+250≤p.L.R) :
    ∃ i i', Rear E (S.script t) v l l' i i' S.first q' := by
  have size := h.age_low
  let P := F.line (erase (S.script t))
  let i := P.chart.step r 220
  obtain ⟨att,num,big,warm⟩ := h.toward 220 (by omega)
  have start : r≤i := P.chart.order_time (Nat.zero_le _) r

  let i' := r'+(i-r)
  have eq : i+r'=i'+r := by unfold i';omega
  have part := e.parted att start eq (by omega)
  refine ⟨i,i',part,by omega,?_,?_,?_,h.visits⟩
  · exact Nat.le_trans (P.chart.order_time (by omega : 220≤age.val) r)
      (Nat.le_of_eq h.raw)
  · have : block (F.changed (S.script t)) i=block (F.changed (S.script t)) r+220 := num
    have := h.length
    omega
  simp only [Almanac.changed,Journal.cost]
  have : 21*s.δ≤(age.val-220)*s.δ := Nat.mul_le_mul_right _ (by omega)
  change P.clock _ i+_ ≤ P.clock _ _
  change P.clock _ i+_ ≤ P.clock _ _ at warm
  omega


end OrbitSeat

end Dossier
end
end GSH.Mixed.Cold

