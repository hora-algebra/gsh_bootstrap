module

public import GSH.Mixed.BrinkSeat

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


theorem usable
    (br : Brink F (S.script t) (S₁.script t') l l' r r')
    (old : S₁.first<r') (atQ : S.first+r'=S₁.position t' j+r) :
    age.val<S₁.span F t' j := by
  have alive := br.paths.move h.inside atQ h.visits
  have len := br.time atQ h.inside
  have b := AtAge.strict old br.other
    (by have := h.inside;omega : r'≤S₁.position t' j)
  rw [elapsed,ite_eq_left alive] at b
  rw [span,capElapsed,ite_eq_left br.suffix.new]
  exact Nat.lt_min.mpr ⟨age.isLt,by have := h.length;omega⟩

theorem settled
    (z : Endorsed S age price z₀)
    (br : Brink F (S.script t) (S₁.script t') l l' r r')
    (old : S₁.first<r') (atQ : S.first+r'=S₁.position t' j+r) :
    Honored F S S₁ t' j z₀ := by
  have yes := h.usable br old atQ
  apply h.honor z (Nat.lt_of_le_of_lt (Nat.zero_le _) yes)
  have eq : S.shift (S₁.advance F t' j z₀)=(r':Int)-r := by
    rw [shift,advance_first];omega
  rw [eq,h.cache,←br.entries.initial age.isLt h.sent h.visits h.inside atQ h.length]
  funext n
  simp only [Pay.Tape.cut]
  split
  · next lo =>
    rw [aperture,Pay.Tape.cut,ite_eq_left (by have := z.width;omega),uncut,
      Pay.Tape.advance,ite_eq_left (by omega)]
  rfl

theorem joined
    (z : Endorsed S age price z₀)
    (late : Late F (erase (S.script t)) (erase (S₁.script (y++t))) l l')
    (past : S₁.first≤l') (low : l+2*s.δ<r)
    (end₀ : S.first+l'=S₁.first+headAt y+l) (long : E.radius+250≤p.L.R) :
    S₁.admitted F (y++t) y.length z₀ ∧
      ∃ i i', Joined E S (S₁.advance F (y++t) y.length z₀) t l l' i i' := by
  let r' := l'+(r-l)
  have eq : r+l'=r'+l := by unfold r';omega
  have atQ : S.first+r'=S₁.position (y++t) y.length+r := by
    rw [position,cut];unfold first at *;omega
  have br := h.edge late past low eq
  have award := h.settled z br (by omega) atQ
  obtain ⟨i,i',a⟩ := h.warm br atQ long
  refine ⟨award.ready,i,i',?_,award.state,award.money⟩
  have same : (S₁.advance F (y++t) y.length z₀).script t=S₁.script (y++t) := by
    simp only [script,advance,Mandate.entered,ite_eq_right z.ordinary,attach,
      List.append_assoc,List.take_left,plain_add]
  rw [same,advance_first]
  exact a

end OrbitSeat

end Dossier
end
end GSH.Mixed.Cold

