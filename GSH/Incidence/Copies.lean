module

public import GSH.Incidence.Age

@[expose] public section

/-! Conversion from copy ages to signed positions in letters. -/
set_option autoImplicit false
namespace GSH.Incidence
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {A M V Aux : Type} {T : Avoider.Action A M V}
    {p : Param} {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {b : Nat}
variable {W : Lens} {y q c z r : Int} {d : Nat} {brief : Option Int}

namespace Lens.picture
variable (h : W.picture y brief r) (qp : 0<q) (short : q≤d) (room : W.cap d≤b)
include h qp short room

theorem letters : span (some (W.display b q brief r))=W.height brief r*q := by
  have w := Int.mul_nonneg h.size.1 (Int.le_of_lt qp)
  have l := Int.mul_le_mul_of_nonneg_right h.size.2.1 (Int.le_of_lt qp)
  have u := Int.mul_le_mul_of_nonneg_left short
    (Int.le_trans h.size.1 h.size.2.1)
  unfold Lens.cap at room
  simp only [span,display]
  omega

theorem within : span (some (W.display b q brief r))≤y*q := by
  rw [h.letters qp short room]
  exact Int.mul_le_mul_of_nonneg_right (by have := h.size; omega) (Int.le_of_lt qp)

theorem margin : span (some (W.display b q brief r))=y*q ∨
    W.Y<span (some (W.display b q brief r)) := by
  rw [h.letters qp short room]
  rcases h.size.2.2 with e|⟨l,_⟩
  · left;rw [e]
  have w := Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) h.size.1
  rw [Int.mul_one] at w
  omega

theorem period : W.T∣y*q-span (some (W.display b q brief r)) := by
  rw [h.letters qp short room,←Int.sub_mul]
  exact Int.dvd_trans h.residue (Int.dvd_mul_right ..)

theorem actual (small : y≤W.Y) : (W.display b q brief r).exact=true ∧
    (W.display b q brief r).span.val=y*q := by
  have e := h.letters qp short room
  cases brief with
  | none => exact False.elim (Int.not_lt_of_ge small h.2.2)
  | some v =>
    have l : y=v := h.2.2.1
    exact ⟨rfl,l.symm ▸ (show ((W.display b q (some v) r).span.val:Int)=v*q from e)⟩

theorem past {m : Record D M V b Aux} (rep : m.y=some (W.display b q brief r))
    (multi : U.total∣W.T) (loc : c=z-y*q) : EqAt U 0 c (m.atU z) := by
  apply EqAt.zero.mpr
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [Record.atU,rep,loc,show z-y*q-(z-span (some (W.display b q brief r)))=
    -(y*q-span (some (W.display b q brief r))) by omega]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_trans multi (h.period qp short room)))

theorem forward {m : Record D M V b Aux} (rep : m.x=some (W.display b q brief r))
    (multi : U.total∣W.T) (loc : c=z+y*q) : EqAt U 0 c (m.atV z) := by
  apply EqAt.zero.mpr
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [Record.atV,rep,loc,show z+y*q-(z+span (some (W.display b q brief r)))=
    y*q-span (some (W.display b q brief r)) by omega]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans multi (h.period qp short room))

end Lens.picture
end
end GSH.Incidence
