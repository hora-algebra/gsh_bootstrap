module

public import GSH.Mixed.Geom.RangeElect

@[expose] public section

/-! The low checkpoint on the actual donor, including a choice
when no nonterminal payment occurs in the usable range. -/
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


variable {a z h t₀ i' j' y₀ : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d}
    {l right : Incidence.Program α M V D₀ b Aux g.d}
    {d₁ : Bid p M V} {fin : F.Final} {hv : Listed V}


theorem Entire.electV (e : Entire J E v) (fin : F.Final) (hv : Listed V)
    (pace : 4*(E.times.near+23)≤E.radius)
    (cache : p.hist≤p.L.k) (cost : 100*(vWindow E+1)≤p.L.d)
    (live : vCap F v a<F.stop (erase v)) :
    ∃ q S w x, VSlot J E v q S w x a := by
  have cover : 100*(p.L.k+1)+3000≤p.L.d := by unfold vWindow vGap at cost;omega
  obtain ⟨i,old,band⟩ := CorridorCost.band (F.measured _ e.segment.1) v cost
    (show 100*(p.hist+1)≤p.L.d by omega) (a:=a) live
  have zone : VRegion E v a i := ⟨cover,old,band⟩
  by_cases hit : (terms J E v fin hv).laterPay i (block (F.changed v) (vCap F v a)-1)
  · exact zone.paid e hit
  exact zone.unpaid e pace hit

theorem Entire.smallV (e : Entire J E v) (op : Operating J E) (fin : F.Final)
    (hv : Listed V) (pace : 4*(E.times.near+23)≤E.radius)
    (cost : 100*(vWindow E+1)≤p.L.d)
    (text : erase v=l++t)
    (live : (F.line (l++t)).chart.step (headAt l+Tape.prospect s k t) p.L.d<F.stop (l++t)) :
    ∃ q S w x, VSlot J E v q S w x (headAt l+Tape.prospect s k t) ∧
      VRange F l t k q := by
  have limit : vCap F v (headAt l+Tape.prospect s k t)<F.stop (erase v) := by
    rw [vCap,text]
    exact live
  obtain ⟨q,S,w,x,ok⟩ := e.electV fin hv pace op.reserve cost limit
  exact ⟨q,S,w,x,ok,ok.range text rfl⟩

end Dossier
end
end GSH.Mixed.Cold
