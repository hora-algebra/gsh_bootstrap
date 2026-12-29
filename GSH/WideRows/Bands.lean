module

public import GSH.RowBounds.Products

@[expose] public section

/-!
Ordinary physical rows for the mixed construction. The source
of a row is allowed any displacement inside its band, including
late displacements with a nonzero guard residue. Only the target
is required to follow the unshifted grid in this lemma.
-/
set_option autoImplicit false
namespace GSH.WideRows
open GSH.High GSH.RowBounds
variable {n k i j : Nat} {τ t a b l a' l' e : Int}
    {F : Frame n τ k} {s src tgt : Family n}

/-- A late source has no congruence restriction. -/
def Source (F : Frame n τ k) (s : Family n) (a : Int) :=
  0≤a ∧ a<(F.lev (s.h.val+1)).W ∧ (s.late=false → F.band s a)

theorem source (h : F.band s a) : Source F s a :=
  ⟨(F.band_width h).1,(F.band_width h).2,fun _ => h⟩

theorem width (h : Source F s a) (l : s.h.val≤j) (u : j<n) :
    0≤a ∧ a≤(F.lev (j+1)).W := by
  have hi := F.grow (show s.h.val+1≤j+1 by omega) (show j+1≤n by omega)
  exact ⟨h.1,Int.le_trans (Int.le_of_lt h.2.1) hi.1⟩

open GSH.Ordinary.Sectors in
theorem common (x : Source F src a) (y : F.band tgt l)
    (x' : Source F src a') (y' : F.band tgt l')
    (same : sector F t src tgt a l e=sector F t src tgt a' l' e)
    (i : Nat) (lo : src.h.val≤i) (hi : i<n) :
    (t-l+a+e)%(F.lev (i+1)).L-a+backshift tgt i l =
      (t-l'+a'+e)%(F.lev (i+1)).L-a'+backshift tgt i l' := by
  obtain ⟨high,low⟩ := Prod.mk.inj same
  have lg := Ordinary.Sectors.room F (show i+1≤n by omega)
  by_cases h : i<tgt.h.val
  · rw [relative F y h,relative F y' h]
    have c := Ordinary.Sectors.room F (show src.h.val+1≤n by omega)
    have div := F.chain (show src.h.val+1≤i+1 by omega) hi
    have fit := Ordinary.Sectors.common c.1 lg.1 div
      (width x (Nat.le_refl _) src.h.isLt) (width x' (Nat.le_refl _) src.h.isLt)
      (reduced F y (by have := F.ap;omega)) (reduced F y' (by have := F.ap;omega))
      (by omega) low
    rw [fit]
  · let j := max src.h.val tgt.h.val
    have bound : j<n := by unfold j; omega
    have lx : src.h.val≤j := Nat.le_max_left _ _
    have ly : tgt.h.val≤j := Nat.le_max_right _ _
    have c := Ordinary.Sectors.room F (show j+1≤n by omega)
    have div := F.chain (show j+1≤i+1 by unfold j;omega) hi
    simp only [backshift,h,false_and,↓reduceIte]
    exact Ordinary.Sectors.common c.1 lg.1 div
      (width x lx bound) (width x' lx bound)
      (base_width F y ly bound) (base_width F y' ly bound) c.2.1 high

theorem room (h : Source F s a) (lo : start s≤i) (hi : i<n) :
    a≤(F.lev (i+1)).C-(F.lev (i+1)).rho := by
  by_cases p : s.late=true
  · simp only [start,p,↓reduceIte] at lo
    have := F.prior_width (i:=i) (by omega)
    rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    have g := F.grow lo (by omega)
    have := h.2.1
    omega
  exact RowBounds.room (h.2.2 (by simpa using p)) lo hi

theorem diameter (x : Source F s a) (y : Source F s b) (lo : start s≤i) (hi : i<n) :
    a-b≤(F.lev i).M+F.a := by
  by_cases p : s.late=true
  · simp only [start,p,↓reduceIte] at lo
    have := F.prior_width (i:=i) (by omega)
    have g := F.grow lo (by omega)
    have := x.2.1
    have := y.1
    omega
  exact diameter_src (x.2.2 (by simpa using p)) (y.2.2 (by simpa using p)) lo hi

end GSH.WideRows
