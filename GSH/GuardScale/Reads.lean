module

public import GSH.GuardBook.Choices

@[expose] public section

/-!
If a physical quantity has a signed component strictly below F,
the block at physical weight F can incur only the bounded
initial carry. The modulus of the physical clock need only be
a positive multiple of the weight times the block size.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook
variable {F Q x y z a b n d t v m k α β : Int}


def Reads (F Q x a : Int) :=
  ∃ v k, Signed F v ∧ x=v+F*(a+Q*k)

theorem lower (h : Digit F x) : Signed F x := Stages.basic_signed h

theorem slice (p : 0<F) (Q x : Int) : Reads F Q x (x/F) := by
  refine ⟨x%F,0,lower (Ordinary.rem p x),?_⟩
  rw [Int.mul_zero,Int.add_zero,Int.emod_add_mul_ediv]

theorem Reads.extend (e : Reads F Q x a) (u : 0<t)
    (b : Signed t α) : Reads (t*F) Q (α+t*x) a := by
  obtain ⟨d,k,f,eq⟩ := e
  refine ⟨α+t*d,k,?_,?_⟩
  · unfold Signed at *
    have lo := Int.mul_le_mul_of_nonneg_left (show -F+1≤d by omega) (Int.le_of_lt u)
    have hi := Int.mul_le_mul_of_nonneg_left (show d≤F-1 by omega) (Int.le_of_lt u)
    rw [Int.mul_add,Int.mul_neg,Int.mul_one] at lo
    rw [Int.mul_sub,Int.mul_one] at hi
    omega
  · rw [eq,Int.mul_add,Int.mul_assoc]
    omega

theorem exact_read (p : 0<F) (h : (x/F)%Q=b%Q) (d : ∃ v k, Digit F v ∧ x=v+F*(a+Q*k)) :
    a%Q=b%Q := by
  obtain ⟨v,k,w,rfl⟩ := d
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt p),Int.ediv_eq_zero_of_lt w.1 w.2,
    Int.zero_add,Int.add_mul_emod_self_left] at h
  exact h

theorem Reads.bounded (p : 0<F) (u : Reads F Q x a) (v : Reads F Q y b)
    (h : Near (F*Q) (x+y) z (300*F)) :
    Close Q 302 (a+b) (z/F) := by
  obtain ⟨c,k,sc,eq⟩ := u
  obtain ⟨d,j,sd,fw⟩ := v
  obtain ⟨i,l,r⟩ := h
  let ε := z - (x+y) - i*(F*Q)
  have lo : -302*F≤c+d+ε := by unfold Signed at *;unfold ε;omega
  have hi : c+d+ε<303*F := by unfold Signed at *;unfold ε;omega
  have de : z=(c+d+ε)+F*((a+b)+Q*(k+j+i)) := by
    unfold ε
    grind
  refine ⟨(c+d+ε)/F,(Int.le_ediv_iff_mul_le p).mpr lo,?_,?_⟩
  · have := (Int.ediv_lt_iff_lt_mul p).mpr hi
    omega
  · have zdiv := congrArg (fun w => w/F) de
    rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt p)] at zdiv
    rw [zdiv,Int.add_comm (a+b),←Int.add_assoc _ (a+b) _,Int.add_mul_emod_self_left]

end
end GSH.GuardScale

