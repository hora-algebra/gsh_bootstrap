module

public import GSH.Mixed.Geom.Ports
public import GSH.Mixed.Geom.Frames

@[expose] public section

/-! Literal powers and the effect of erasing complete turns. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Mix.Period GSH.Mix.Residues GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V : Type} {g : RawScale} {R : Raw α g}

theorem power_add (u : Word α) (m n : Nat) :
    power u (m+n) = power u m ++ power u n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [Nat.add_succ,power,ih,power,List.append_assoc]

theorem power_comm (u : Word α) (m n : Nat) :
    power u m ++ power u n = power u n ++ power u m := by
  rw [←power_add,Nat.add_comm,power_add]

theorem part_append (w : Word α) {x y z : Nat} (xy : x ≤ y) (yz : y ≤ z) :
    part w x y ++ part w y z = part w x z := by
  unfold part
  rw [←show (w.drop x).drop (y-x)=w.drop y by
    rw [List.drop_drop,Nat.add_sub_of_le xy]]
  rw [←List.take_add,show y-x+(z-y)=z-x by omega]

theorem part_length (w : Word α) {x y : Nat} (hy : y ≤ w.length) :
    (part w x y).length = y-x := by
  simp only [part,List.length_take,List.length_drop]
  omega

theorem shifted_least {q : Int} {f : Line α} (a : Least q f) (l : Int) :
    Least q (shift f l) := by
  refine ⟨a.1,a.2.1.translate l,?_⟩
  intro t pos per
  apply a.2.2 t pos
  intro i
  have h := per (i-l)
  unfold shift at h
  rw [show l+(i-l+t)=i+t by omega,show l+(i-l)=i by omega] at h
  exact h

/-- The only eventual-power identity needed for products. -/
def Stable (T : Action α M V) (K : Control R) : Prop :=
  ∀ (u : Word α) (m z : Nat), K.τ₀ ≤ m → g.period ∣ z →
    T.prod (power u (z+m)) = T.prod (power u m)

namespace Run
variable (A : Run α) (R : Raw α g)

def template := R.template A.q A.f
def phase (i : Fin g.d) := A.f ((R.phase A.q A.f:Int)+i.val)

@[simp] theorem template_length : (A.template R).length=A.q := by
  unfold template Raw.template
  rw [cut_len]
  omega

variable {A R} {w : Word α} {L : Nat} {p : Prior} {K : Control R}

theorem Yes.phase (a : A.Yes R w L) :
    ∃ f : Line α, Least A.q f ∧ ∀ i : Fin g.d, f i.val = A.phase R i :=
  ⟨_,shifted_least a.support.primitive (R.phase A.q A.f),fun _ => rfl⟩

theorem Yes.block (a : A.Yes R w L) :
    (List.ofFn (A.phase R)).take A.q = A.template R := by
  apply List.ext_getElem
  · rw [List.length_take,List.length_ofFn,template_length,Nat.min_eq_left a.small]
  intro i _ _
  rw [List.getElem_take,List.getElem_ofFn]
  unfold template Raw.template
  erw [cut_get] <;> rfl

theorem Yes.cut (a : A.Yes R w L) (x m : Nat) :
    GSH.High.cut A.f (A.pos R x) (A.pos R (x+m)) = power (A.template R) m := by
  unfold template Raw.template
  obtain ⟨k,eq⟩ := difference (a.support.aligned x)
  change (A.pos R x:Int) = _ at eq
  have same : shift A.f (k*A.q)=A.f := by
    funext i
    unfold shift
    rw [Int.add_comm,a.support.primitive.2.1.all]
  rw [←cut_power a.support.primitive.2.1 a.support.primitive.1]
  have upper : (A.pos R (x+m):Int) =
        k*A.q+(R.phase A.q A.f + (m:Int)*A.q) := by
    rw [pos_add,Int.natCast_add,eq,Int.natCast_mul]
    omega
  rw [eq,upper,Int.add_comm (R.phase A.q A.f : Int) (k*A.q),←cut_shift,same]

theorem Yes.part (a : A.Yes R w L) (l : 0<L) {x m : Nat} (fit : x+m ≤ A.count R) :
    GSH.Avoider.part w (A.pos R x) (A.pos R (x+m)) = power (A.template R) m := by
  have := a.inner l
  have := a.offset
  have := a.support.right
  have := A.pos_start R x
  have := show A.pos R (x+m) ≤ A.stop R from pos_mono fit
  rw [←cut_line R.letter w (pos_mono (Nat.le_add_right _ _)) (by omega),
    cut_sub a.support.letters (by omega) (by omega),a.cut]

end Run
end
end GSH.Mixed.Geom
