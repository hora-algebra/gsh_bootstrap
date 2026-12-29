module

public import GSH.Mixed.Geom.Immediate

@[expose] public section

/-!
Unilateral exterior guards. These tests concern only a literal
factor, its periodic substrings and their prescribed alignments.
In particular they do not assume a witness for maximality at
either edge of the inspected strip.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b m n : Nat}

def Bare (R : Raw α g) (w : Word α) (a b m : Nat) : Prop :=
  ∀ (q : Nat) (h : Line α) (x : Nat), q≤g.d → Least q h →
    (x:Int)%q=(R.phase q h:Int)%q →
    a≤x → x+m*q≤b → x+m*q≤w.length →
      ¬ Same x (x+(m:Int)*q) (line R.letter w) h

namespace Bare
variable (h : Bare R w a b m)
include h

theorem inside (left : a≤i) (right : j≤b) : Bare R w i j m :=
  fun q f x small least align l r => h q f x small least align (Nat.le_trans left l)
    (Nat.le_trans r right)

theorem aligned (yes : F.Yes R w L) (positive : 0<L) (fit : i+m≤F.count R)
    (left : a≤F.pos R i) (right : F.pos R (i+m) ≤ b) : False := by
  have node := F.pos_start R i
  have := yes.offset
  have := yes.support.right
  have inside := Nat.le_trans (Run.pos_mono (R:=R) fit) (yes.inner positive).1
  rw [F.pos_add] at right inside
  exact h F.q F.f (F.pos R i) yes.small yes.support.primitive (yes.support.aligned i) left right (by omega)
    (fun z l r => yes.support.letters _ (by omega) (by omega))

theorem no_large (yes : F.Yes R w L) (positive : 0<L) (left : a≤F.start R)
    (right : F.stop R ≤ b) : F.count R < m := by
  apply Nat.lt_of_not_ge
  intro big
  exact h.aligned yes positive (i:=0) (by omega) (by simpa using left)
    (Nat.le_trans (Run.pos_mono (by omega)) right)

theorem starts (yes : F.Yes R w L) (positive : 0<L) (left : a≤F.start R)
    (room : F.start R + m*g.d ≤ b) : F.count R < m := by
  apply Nat.lt_of_not_ge
  intro big
  exact h.aligned yes positive (i:=0) (by omega) (by simpa using left)
    (by rw [F.pos_add,F.pos_zero]; have := Nat.mul_le_mul_left m yes.small; omega)

end Bare
end
end GSH.Mixed.Geom
