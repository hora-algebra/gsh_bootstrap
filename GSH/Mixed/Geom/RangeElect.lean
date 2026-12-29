module

public import GSH.Mixed.Geom.RangeRegion

@[expose] public section

/-! Elect the latest paid target if one occurs, otherwise
compare two separated groups of clean points. This argument
also covers terminal orders absent from the discharge list. -/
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


namespace VRegion
variable (zone : VRegion E v a i) (e : Entire J E v)
include zone e

theorem paid
    (hit : (terms J E v fin hv).laterPay i (block (F.changed v) (vCap F v a)-1)) :
    ∃ q S w x, VSlot J E v q S w x a := by
  obtain ⟨j,lo,hi,pay,no⟩ := (terms J E v fin hv).lastPay hit
  have inside : j<block (F.changed v) (vCap F v a) := by have := zone.width;omega
  have now : j<count (F.changed v) := Nat.lt_of_lt_of_le inside (Line.last ..)
  obtain ⟨S,w,x,loc⟩ := e.locate (Journal.live.mp now)
  have visit : Attend (F.changed v) (Turn (F.changed v) j) :=
    attend_iff.mpr ⟨j,now,rfl⟩
  have start := loc.paid_site visit (turn_block now) pay
  exact ⟨_,S,w,x,zone.finish loc lo inside no (paid_clean fin hv pay now)
    (Or.inl (loc.initial start))⟩

theorem unpaid
    (pace : 4*(E.times.near+23)≤E.radius)
    (no : ¬(terms J E v fin hv).laterPay i (block (F.changed v) (vCap F v a)-1)) :
    ∃ q S w x, VSlot J E v q S w x a := by
  have old := zone.earlier
  have bound := zone.width
  have none {l r : Nat} (lo : i≤l) (hi : r≤block (F.changed v) (vCap F v a)-1) :
      ¬(terms J E v fin hv).laterPay l r :=
    fun ⟨n,f,g,h⟩ => no ⟨n,Nat.le_trans lo f,Nat.le_trans g hi,h⟩
  let z := i+stride E.times.near+vGap E+1
  have le : i+stride E.times.near ≤ i+vWindow E := by unfold vWindow;omega
  have hi : z+stride E.times.near ≤ i+vWindow E := by unfold z vWindow;omega
  obtain ⟨j,low,up,first⟩ :=
    e.find_clean (by omega) pace (zone.room le) (none (Nat.le_refl _) (by omega))
  obtain ⟨m,later,upper,next⟩ :=
    e.find_clean (by omega) pace (zone.room hi) (none (by unfold z;omega) (by omega))
  have step : j+vGap E<m := by unfold z at later;omega
  have left := zone.room (Nat.le_trans up le)
  have right := zone.room (Nat.le_trans upper hi)
  obtain ⟨S,w,x,here⟩ := e.locate (Journal.live.mp left)
  obtain ⟨S',w',y,there⟩ := e.locate (Journal.live.mp right)
  rcases here.mature_pair there (turn_block left) (turn_block right)
      (by omega) step (none low (by omega)) with early|late
  · exact ⟨_,_,_,_,zone.finish here low (by omega)
      (none (by omega) (Nat.le_refl _)) first (Or.inr ⟨by omega,early⟩)⟩
  · exact ⟨_,_,_,_,zone.finish there (by omega) (by omega)
      (none (by omega) (Nat.le_refl _)) next (Or.inr ⟨by omega,late⟩)⟩

end VRegion

end Dossier
end
end GSH.Mixed.Cold
