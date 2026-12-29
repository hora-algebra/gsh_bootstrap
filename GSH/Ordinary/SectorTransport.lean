module

public import GSH.Ordinary.SectorBlocks
public import GSH.High.Sectors
public import GSH.High.Bounds

@[expose] public section

/-!
The simultaneous four sectors in §§2.8 and 4.5. All choices are literal,
independent of the word or of any guessed breakpoint.
-/

set_option autoImplicit false
namespace GSH.Ordinary.Sectors
open GSH.High
variable {n k i j : Nat} {τ t a l a' l' e : Int}
    (F : Frame n τ k) {src tgt : Family n}

def reduce (tgt : Family n) (l : Int) :=
  if tgt.late then 0 else l-(F.lev (tgt.h.val+1)).T

def sector (t : Int) (src tgt : Family n) (a l e : Int) : Bool × Bool :=
  (side (F.lev (max src.h.val tgt.h.val+1)).L (t-l+a+e),
   side (F.lev (src.h.val+1)).L (t-reduce F tgt l+a+e))

theorem reduced (h : F.band tgt l) (p : 0≤F.a) :
    0≤reduce F tgt l ∧ reduce F tgt l≤F.a := by
  unfold Frame.band at h
  unfold reduce
  split
  · exact ⟨Int.le_refl _,p⟩
  · next n =>
    simp [n] at h
    omega

theorem relative (h : F.band tgt l) (lt : i<tgt.h.val) :
    (t-l+a+e)%(F.lev (i+1)).L-a+backshift tgt i l =
    formula t a (reduce F tgt l) e (F.lev (i+1)).L+
      (if tgt.late then 0 else (F.lev (tgt.h.val+1)).T) := by
  have div := F.link (show i+1≤tgt.h.val by omega) tgt.h.isLt
  by_cases late : tgt.late=true
  · simp only [backshift,lt,late,and_self,↓reduceIte,reduce,Int.add_zero]
    simp only [Frame.band,late,↓reduceIte] at h
    exact (Int.add_zero _).symm.trans (subtract_late (Int.dvd_trans div h.2.2))
  · simp [backshift,late,reduce]
    exact subtract_early div

end GSH.Ordinary.Sectors

namespace GSH.Ordinary.Sectors
open GSH.High
variable {n k i j : Nat} {τ t a l a' l' e : Int}
    (F : Frame n τ k) {src tgt : Family n}

theorem room (h : i≤n) :
    0<(F.lev i).L ∧ (F.lev i).W+(F.lev i).W≤(F.lev i).L ∧ F.a≤(F.lev i).W := by
  obtain ⟨_,_,_,_,_,_⟩ := F.general h
  omega

theorem base_width (h : F.band src a) (l : src.h.val≤j) (u : j<n) :
    0≤a ∧ a≤(F.lev (j+1)).W := by
  have lo := F.band_width h
  have hi := F.grow (show src.h.val+1≤j+1 by omega) (show j+1≤n by omega)
  omega

theorem formulas (x : F.band src a) (y : F.band tgt l)
    (x' : F.band src a') (y' : F.band tgt l')
    (same : sector F t src tgt a l e=sector F t src tgt a' l' e)
    (i : Nat) (lo : src.h.val≤i) (hi : i<n) :
    (t-l+a+e)%(F.lev (i+1)).L-a+backshift tgt i l =
      (t-l'+a'+e)%(F.lev (i+1)).L-a'+backshift tgt i l' := by
  obtain ⟨high,low⟩ := Prod.mk.inj same
  have lg := room F (show i+1≤n by omega)
  by_cases h : i<tgt.h.val
  · rw [relative F y h,relative F y' h]
    have c := room F (show src.h.val+1≤n by omega)
    have div := F.chain (show src.h.val+1≤i+1 by omega) hi
    have fit := common c.1 lg.1 div
      (base_width F x (Nat.le_refl _) src.h.isLt) (base_width F x' (Nat.le_refl _) src.h.isLt)
      (reduced F y (by have := F.ap;omega)) (reduced F y' (by have := F.ap;omega))
      (by omega) low
    rw [fit]
  · let j := max src.h.val tgt.h.val
    have bound : j<n := by unfold j; omega
    have lx : src.h.val≤j := Nat.le_max_left _ _
    have ly : tgt.h.val≤j := Nat.le_max_right _ _
    have c := room F (show j+1≤n by omega)
    have div := F.chain (show j+1≤i+1 by unfold j;omega) hi
    simp only [backshift,h,false_and,↓reduceIte]
    exact common c.1 lg.1 div
      (base_width F x lx bound) (base_width F x' lx bound)
      (base_width F y ly bound) (base_width F y' ly bound) c.2.1 high

end GSH.Ordinary.Sectors

namespace GSH.High.Frame
variable {n k : Nat} {τ : Int}

/-- The same two bits serve all subsequent caps, for every integer error. -/
theorem sectors (F : Frame n τ k) : Nonempty (Sectors F) :=
  ⟨Ordinary.Sectors.sector F,fun x y u v h => Ordinary.Sectors.formulas F x y u v h⟩

end GSH.High.Frame
