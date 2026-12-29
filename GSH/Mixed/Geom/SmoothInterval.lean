module

public import GSH.Mixed.Geom.QuietInterval

@[expose] public section

/-! The full product and all literal letters of each completed
transaction are the same. No cancellation is involved. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider GSH.High
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i j h : Nat} {a : α}

variable {t₀ u₀ : Tape α M D d}

namespace Smooth
variable (prf : Smooth a t₀ u₀ x)
include prf

theorem literal (lt : i<x) :
    line a (letters t₀) i=line a (letters u₀) i := by
  obtain ⟨l,v,w,rfl,rfl,_,_,same⟩ := prf
  by_cases early : i<headAt l
  · simp only [line,Int.toNat_natCast,letters_append,List.getElem?_append_left early]
  exact same _ (by omega) lt

theorem take (earlier : j≤x) :
    (letters t₀).take j=(letters u₀).take j := by
  have := prf.lengths
  apply List.ext_getElem
  · rw [List.length_take,List.length_take]
    omega
  intro i hi hi'
  rw [List.length_take] at hi
  have r := prf.literal (i:=i) (by omega)
  unfold line at r
  rw [Int.toNat_natCast,List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)] at r
  rw [List.getElem_take,List.getElem_take]
  exact r

theorem letters_eq (lo : i≤j) (hi : j≤x) :
    letters (between t₀ i j)=letters (between u₀ i j) := by
  have := prf.lengths
  rw [letters_between lo (by unfold headAt;omega),letters_between lo (by unfold headAt;omega),
    prf.take hi]

theorem prod_eq (laws : Laws T) (lo : i≤j) (hi : j≤x) :
    prod T (between t₀ i j)=prod T (between u₀ i j) := by
  have lit := prf.letters_eq lo hi
  obtain ⟨l,v,w,rfl,rfl,p,q,_⟩ := prf
  by_cases endAt : j≤headAt l
  · simp only [between,index_first endAt,index_first (Nat.le_trans lo endAt),
      List.take_append_of_le_length (index_le l j)]
  have stop : headAt l<j := by omega
  have clearL : ∀ k, k<j-headAt l → ¬Touches v k :=
    fun k _ => p.clear k (by omega)
  have clearR : ∀ k, k<j-headAt l → ¬Touches w k :=
    fun k _ => q.clear k (by omega)
  by_cases earlier : i≤headAt l
  · rw [between_reaches earlier stop,between_reaches earlier stop,letters_append,letters_append] at lit
    rw [between_reaches earlier stop,between_reaches earlier stop,prod_append laws,prod_append laws,
      prod_between_clear laws (Nat.zero_le _) clearL,prod_between_clear laws (Nat.zero_le _) clearR,
      List.append_cancel_left lit]
  have first : headAt l<i := by omega
  rw [between_near first stop,between_near first stop] at lit
  rw [between_near first stop,between_near first stop,
    prod_between_clear laws (by omega) clearL,prod_between_clear laws (by omega) clearR,lit]

end Smooth
end
end GSH.Mixed.Geom.Tape
