module

public import GSH.Mixed.Raw

@[expose] public section

/-!
A phase-aligned stretch of z entire turns is a literal list of z
pads. The outer soundness proof, in contrast, permits arbitrary
lists of pads with unrelated templates.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.High GSH.Mix.Period GSH.Mix.Residues
open scoped Classical
noncomputable section

namespace RawScale
def period (g : RawScale) := g.turns*g.base

theorem period_bound {g : RawScale} {q : Nat} (small : q ≤ g.d) :
    g.period*q ≤ g.exposure := by
  unfold period exposure
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right g.turns 2000)) small
end RawScale

namespace Raw
variable {α : Type} {g : RawScale} {w : Word α} {q l r x y z : Nat}
  {f : Line α} (R : Raw α g)

def template (q : Nat) (f : Line α) :=
  cut f (R.phase q f) ((R.phase q f : Int)+q)

def pad : Lang α := fun u =>
  ∃ q f, q ≤ g.d ∧ Least q f ∧ u=Avoider.power (R.template q f) g.period

theorem pad_bound (use : R.pad w) : 0 < w.length ∧ w.length ≤ g.limit := by
  obtain ⟨q,f,small,a,rfl⟩ := use
  unfold template
  rw [←cut_power a.2.1 a.1,cut_len]
  have len := RawScale.period_bound (g:=g) small
  have pos : 0<g.period*q := Nat.mul_pos (Nat.mul_pos R.positive
    (by have := g.thick; omega)) (by have := a.1; omega)
  rw [←Int.natCast_mul]
  unfold RawScale.limit
  omega

variable {R}

theorem Support.aligned (s : R.Support w l r q f) (x : Nat) :
    (((R.first f q l+x*q : Nat) : Int)%q)=(R.phase q f : Int)%q := by
  simp only [first,Int.natCast_add,Int.natCast_mul]
  rw [Int.add_mul_emod_self_right,Int.toNat_of_nonneg
    (Int.emod_nonneg _ (Int.ne_of_gt s.primitive.1)),Int.add_emod_emod]
  congr 1
  omega

theorem Support.one_pad (s : R.Support w l r q f) (x : Nat) :
    R.pad (cut f (R.first f q l+x*q : Nat)
      (R.first f q l+(x+g.period)*q : Nat)) := by
  refine ⟨q,f,s.small,s.primitive,?_⟩
  unfold template
  obtain ⟨k,eq⟩ := difference (s.aligned x)
  have same : shift f (k*q)=f := by
    funext i
    unfold shift
    rw [Int.add_comm,s.primitive.2.1.all]
  rw [←cut_power s.primitive.2.1 s.primitive.1]
  have upper :
      ((R.first f q l+(x+g.period)*q : Nat) : Int)=
        k*q+(R.phase q f + (g.period : Int)*q) := by
    rw [Nat.add_mul,←Nat.add_assoc,Int.natCast_add,eq,Int.natCast_mul]
    omega
  rw [eq,upper,Int.add_comm (R.phase q f : Int) (k*q),←cut_shift,same]

theorem Support.iter_pads (s : R.Support w l r q f) (x z : Nat) :
    Iter R.pad (cut f (R.first f q l+x*q : Nat)
      (R.first f q l+(x+z*g.period)*q : Nat)) := by
  induction z generalizing x with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,cut_empty (Int.le_refl _)]
    exact .nil
  | succ z ih =>
    rw [Nat.succ_mul,show x+(z*g.period+g.period)=(x+g.period)+z*g.period by omega]
    have lo : x*q ≤ (x+g.period)*q := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hi : (x+g.period)*q ≤ (x+g.period+z*g.period)*q :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    rw [cut_add (i:=(R.first f q l+(x+g.period)*q : Nat)) (by omega) (by omega)]
    exact .cons (s.one_pad x) (ih _)

end Raw
end
end GSH.Mixed
