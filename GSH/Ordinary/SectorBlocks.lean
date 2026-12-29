module

public import GSH.Ordinary.Blocks

@[expose] public section

/-!
One-bit simultaneous control of affine residues on a divisible chain.
We record the parity of the quotient at the smallest relevant modulus.
The argument may be unbounded in either direction.
-/

set_option autoImplicit false
namespace GSH.Ordinary.Sectors
variable {q L t ε u v x x' y y' g : Int}

def side (q z : Int) := decide ((z/q)%2=0)

theorem one_gap (p : 0<q) (h : x≤y+q) : x/q≤y/q+1 := by
  have a := Int.ediv_le_ediv p (show x≤y+q*1 by omega)
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt p)] at a
  exact a

theorem equal (p : 0<q) (near : -q≤x-y ∧ x-y≤q)
    (h : side q x=side q y) : x/q=y/q := by
  have a := one_gap (x:=x) (y:=y) p (by omega)
  have b := one_gap (x:=y) (y:=x) p (by omega)
  have eq : ((x/q)%2=0) ↔ ((y/q)%2=0) := decide_eq_decide.mp h
  omega

def formula (t x y ε L : Int) := (t-y+x+ε)%L-x+y

theorem common (p : 0<q) (l : 0<L) (d : q∣L)
    (a : 0≤x ∧ x≤u) (b : 0≤x' ∧ x'≤u)
    (c : 0≤y ∧ y≤v) (f : 0≤y' ∧ y'≤v) (n : u+v≤q)
    (h : side q (t-y+x+ε)=side q (t-y'+x'+ε)) :
    formula t x y ε L=formula t x' y' ε L := by
  have k := upper p l d (equal p (by omega) h)
  have A := Int.emod_add_mul_ediv (t-y+x+ε) L
  have B := Int.emod_add_mul_ediv (t-y'+x'+ε) L
  rw [k] at A
  unfold formula
  omega

theorem trim (h : L∣g) :
    (t-(y+g)+x+ε)%L = (t-y+x+ε)%L := by
  obtain ⟨m,e⟩ := h
  rw [show t-(y+g)+x+ε=t-y+x+ε+L*(-m) by rw [Int.mul_neg];omega,
    Int.add_mul_emod_self_left]

theorem subtract_early (h : L∣g) :
    (t-y+x+ε)%L-x+y=formula t x (y-g) ε L+g := by
  have v := trim (t:=t) (x:=x) (y:=y-g) (ε:=ε) h
  rw [Int.sub_add_cancel] at v
  unfold formula
  rw [v]
  omega

theorem subtract_late (h : L∣y) :
    (t-y+x+ε)%L-x+0=formula t x 0 ε L := by
  have v := trim (t:=t) (x:=x) (y:=0) (ε:=ε) h
  rw [Int.zero_add] at v
  unfold formula
  rw [v]

end GSH.Ordinary.Sectors
