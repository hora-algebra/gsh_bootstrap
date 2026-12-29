module

public import GSH.Mix.Grid
public import GSH.Mix.Residues

@[expose] public section

/-!
Explicit deterministic reset-free grids. A period comprises h−1
ordinary tiles followed by one tile extended by one letter.
-/

set_option autoImplicit false
namespace GSH.Mix.Tiles
open GSH.Mix.Residues

def first (S l x : Int) := x-(x-l)%S
def plain (P l : Int) : Grid := fun x => ⟨first P l x,0⟩
def span (h P : Int) := h*P+1
def last (h P z : Int) := z+(h-1)*P

def periodic (h P l : Int) : Grid := fun x =>
  let z := first (span h P) l x
  if x<last h P z then plain P z x else ⟨last h P z,1⟩

variable {h P S l x y a B : Int}

theorem first_eq (_p : 0<S) (eq : a%S=l%S)
    (lo : a≤x) (hi : x<a+S) : first S l x=a := by
  have r := congr_sub (x:=x) (y:=x) rfl eq.symm
  rw [Int.emod_eq_of_lt (by omega : 0≤x-a) (by omega)] at r
  unfold first
  omega

theorem first_range (p : 0<S) (l x : Int) : first S l x≤x ∧ x<first S l x+S := by
  have lo := Int.emod_nonneg (x-l) (Int.ne_of_gt p)
  have hi := Int.emod_lt_of_pos (x-l) p
  unfold first
  omega

theorem first_mod (S l x : Int) : first S l x%S=l%S := by
  have e := Int.mul_ediv_add_emod (x-l) S
  rw [show first S l x=l+((x-l)/S)*S by
    unfold first;rw [Int.mul_comm ((x-l)/S)];omega,Int.add_mul_emod_self_right]

theorem first_at (p : 0<S) (eq : x%S=l%S) : first S l x=x :=
  first_eq p eq (by omega) (by omega)

theorem first_spacing (p : 0<S) (same : x%S=y%S) (lt : x<y) : x+S≤y := by
  obtain ⟨k,e⟩ := difference same.symm
  by_cases low : k<1
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (show k≤0 by omega) (Int.le_of_lt p)
    omega
  have := Int.mul_le_mul_of_nonneg_right (show 1≤k by omega) (Int.le_of_lt p)
  omega

theorem first_below (p : 0<S) (eq : y%S=l%S) (lt : x<y) : first S l x+S≤y := by
  have range := first_range p l x
  exact first_spacing p ((first_mod _ _ _).trans eq.symm) (by omega)

theorem first_above (p : 0<S) (eq : y%S=l%S) (le : y≤x) : y≤first S l x := by
  by_cases low : first S l x<y
  · have gap := first_spacing p ((first_mod _ _ _).trans eq.symm) low
    have := first_range p l x
    omega
  omega

theorem first_translate (S l x j : Int) :
    first S l (x+j*S)=first S l x+j*S := by
  unfold first
  rw [show x+j*S-l=x-l+j*S by omega,Int.add_mul_emod_self_right]
  omega

theorem plain_ok (p : 0<P) (l B : Int) : Valid P B (plain P l) := by
  refine ⟨p,fun _ => Or.inl rfl,?_,?_,?_⟩
  · intro x
    simpa [Tile.contains,plain,Tile.finish] using first_range p l x
  · intro x y a
    simp only [Tile.contains,plain,Tile.finish,Int.add_zero] at a
    simp only [plain,first_eq p (first_mod _ _ _) a.1 a.2]
  · intro x y hx
    simp [plain] at hx

theorem cycle_pos (p : 0<P) (t : 1<h) : 0<span h P := by
  have := Int.mul_pos (show 0<h by omega) p
  unfold span
  omega

theorem last_eq (h P z : Int) : last h P z+P+1=z+span h P := by
  unfold last span
  rw [Int.sub_mul,Int.one_mul]
  omega

theorem last_lt (p : 0<P) (t : 1<h) (z : Int) : z<last h P z := by
  have := Int.mul_pos (show 0<h-1 by omega) p
  unfold last
  omega

theorem last_mod (h P z : Int) : last h P z%P=z%P :=
  Int.add_mul_emod_self_right _ _ _

theorem periodic_at (p : 0<P) (t : 1<h) (eq : x%span h P=l%span h P) :
    periodic h P l x=⟨x,0⟩ := by
  simp [periodic,first_at (cycle_pos p t) eq,last_lt p t,plain,first_at p rfl]


theorem periodic_long {t : Int} (eq : (periodic h P l x).extra=1)
    (z : first (span h P) l x=t) :
    (periodic h P l x).start=last h P t := by
  unfold periodic at eq ⊢
  rw [z] at eq ⊢
  dsimp only at eq ⊢
  split
  · rename_i a
    simp [a,plain] at eq
  · rfl

theorem periodic_ok (p : 0<P) (t : 1<h) (space : B≤span h P) (l : Int) :
    Valid P B (periodic h P l) := by
  have pos := cycle_pos p t
  refine ⟨p,?_,?_,?_,?_⟩
  · intro x
    unfold periodic
    dsimp only
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro x
    let z := first (span h P) l x
    have band : z≤x ∧ x<z+span h P := first_range pos l x
    have eq := last_eq h P z
    change (if x<last h P z then plain P z x else Tile.mk (last h P z) 1).contains P x
    split
    · exact (plain_ok p z B).inside x
    · simp only [Tile.contains,Tile.finish]
      omega
  · intro x y inside
    let z := first (span h P) l x
    have band : z≤x ∧ x<z+span h P := first_range pos l x
    have eq := last_eq h P z
    have lt := last_lt p t z
    have a : periodic h P l x =
        if x<last h P z then plain P z x else Tile.mk (last h P z) 1 := rfl
    rw [a] at inside ⊢
    by_cases firstPart : x<last h P z
    · rw [ite_eq_left firstPart] at inside ⊢
      have b := (plain_ok p z B).same _ _ inside
      have end₀ := first_below p (last_mod _ _ _) firstPart
      have start := first_above (l:=z) p rfl band.1
      simp only [Tile.contains,Tile.finish,plain,Int.add_zero] at inside
      have same : first (span h P) l y=z := first_eq pos
        (first_mod _ _ _) (by omega) (by omega)
      simp [periodic,same,show y<last h P z by omega,b]
    · rw [ite_eq_right firstPart] at inside ⊢
      simp only [Tile.contains,Tile.finish] at inside
      have same : first (span h P) l y=z := first_eq pos
        (first_mod _ _ _) (by omega) (by omega)
      simp [periodic,same,show ¬y<last h P z by omega]
  · intro x y ex ey lt
    rw [periodic_long ex rfl,periodic_long ey rfl] at lt ⊢
    unfold last at lt ⊢
    have a := first_spacing pos ((first_mod _ l x).trans (first_mod _ l y).symm)
      (by omega)
    omega

theorem periodic_move (h P l x j : Int) :
    periodic h P l (x+j*span h P) = (periodic h P l x).move (j*span h P) := by
  let S := span h P
  let z := first S l x
  have same : first S l (x+j*S)=z+j*S := first_translate _ _ _ _
  have late : last h P (z+j*S)=last h P z+j*S := by unfold last; omega
  have reg : plain P (z+j*S) (x+j*S)=(plain P z x).move (j*S) := by
    simp only [plain,first,Tile.move,show x+j*S-(z+j*S)=x-z by omega]
    congr 1
    omega
  change (if x+j*S < last h P (first S l (x+j*S)) then
     plain P (first S l (x+j*S)) (x+j*S) else ⟨last h P (first S l (x+j*S)),1⟩) =
     Tile.move (if x<last h P z then plain P z x else ⟨last h P z,1⟩) (j*S)
  rw [same,late,reg]
  split
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]
    rfl

theorem periodic_first_extended (p : 0<P) (t : 1<h)
    (le : l≤x) (ex : (periodic h P l x).extra=1) :
    l+(h-1)*P≤(periodic h P l x).start := by
  rw [periodic_long ex rfl,last]
  have := first_above (l:=l) (cycle_pos p t) rfl le
  omega

end GSH.Mix.Tiles
