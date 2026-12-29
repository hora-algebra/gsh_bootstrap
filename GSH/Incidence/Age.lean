module

public import GSH.Incidence.Compare

@[expose] public section

/-!
Chapter 18.2. A single observation is either exact or a residue
with proof of sufficient depth. The computed representative only
uses this projection. No physical age bound occurs in it.
-/
set_option autoImplicit false
namespace GSH.Incidence
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {A M V Aux : Type} {T : Avoider.Action A M V}
    {p : Param} {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {b : Nat}

structure Lens where
  T : Int
  Y : Int
  Z : Int
  tp : 0<T
  yp : 0≤Y
  order : Y≤Z

namespace Lens
variable (W : Lens) {y q : Int} {d : Nat} {brief : Option Int} {r : Int}

def picture (y : Int) (brief : Option Int) (r : Int) :=
  0≤y ∧ r%W.T=y%W.T ∧
    match brief with
    | some a => y=a ∧ y≤W.Z
    | none => W.Y<y

def height (brief : Option Int) (r : Int) :=
  brief.getD (W.Y+1+(r-W.Y-1)%W.T)

def cap (d : Nat) := ((max W.Z (W.Y+W.T))*d).toNat

def display (b : Nat) (q : Int) (brief : Option Int) (r : Int) : Gap b :=
  ⟨⟨min b (W.height brief r*q).toNat,by omega⟩,brief.isSome⟩

variable {W}

namespace picture
variable (h : W.picture y brief r)
include h

theorem residue : W.T∣y-W.height brief r := by
  cases brief with
  | some a =>
    have e : y=a := h.2.2.1
    simp [height,e]
  | none =>
    have l := Mix.Residues.congr_sub (Mix.Residues.congr_sub h.2.1
      (u:=W.Y) rfl) (u:=1) rfl
    have a : W.T∣y-W.Y-1-(r-W.Y-1)%W.T :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by rw [Int.emod_emod,l]) |>
        Int.dvd_of_emod_eq_zero
    rw [show y-W.height none r=y-W.Y-1-(r-W.Y-1)%W.T by
      simp only [height,Option.getD_none];omega]
    exact a

theorem size : 0≤W.height brief r ∧ W.height brief r≤max W.Z (W.Y+W.T) ∧
    (W.height brief r=y ∨ (W.Y<W.height brief r ∧ W.height brief r≤y)) := by
  cases brief with
  | some a =>
    have e : y=a ∧ y≤W.Z := h.2.2
    have := h.1
    simp only [height,Option.getD_some]
    omega
  | none =>
    have e : W.Y<y := h.2.2
    have l := Mix.Residues.congr_sub (Mix.Residues.congr_sub h.2.1
      (u:=W.Y) rfl) (u:=1) rfl
    have := Int.emod_nonneg (y-W.Y-1) (Int.ne_of_gt W.tp)
    have := Int.emod_lt_of_pos (y-W.Y-1) W.tp
    have := Int.emod_add_mul_ediv (y-W.Y-1) W.T
    have := Int.mul_nonneg (Int.le_of_lt W.tp)
      (Int.ediv_nonneg (show 0≤y-W.Y-1 by omega) (Int.le_of_lt W.tp))
    have := W.yp
    simp only [height,Option.getD_none,l]
    omega

end picture
end Lens
end
end GSH.Incidence
