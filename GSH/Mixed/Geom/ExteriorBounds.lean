module

public import GSH.Mixed.Geom.Exterior

@[expose] public section

/-!
A long support cannot enter an inner strip from outside its
guard. Both orientations and the ceiling to the first alignment
are included. The guard also excludes an unseen deletion that
could alter the literal end of a preceding support.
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

namespace Run.Yes

theorem ceiling (yes : F.Yes R w L) (left : F.lo≤p.out) :
    F.input R p < p.out+F.q := by
  have := yes.offset
  have := yes.positive
  have := Nat.div_mul_le_self (p.out-F.start R+(F.q-1)) F.q
  by_cases e : p.out≤F.start R
  · rw [Run.input,yes.first_input e,F.pos_zero]
    omega
  unfold Run.input Run.pos Run.entry
  omega

end Run.Yes

namespace Bare
variable (h : Bare R w a b m)
include h

theorem ends (yes : F.Yes R w L) (positive : 0<L)
    (right : F.stop R ≤ b) (room : a+m*g.d≤F.stop R) : F.count R<m := by
  apply Nat.lt_of_not_ge
  intro many
  let i := F.count R-m
  have eq : i+m=F.count R := Nat.sub_add_cancel many
  have last : F.pos R (i+m)=F.stop R := by rw [eq];rfl
  apply h.aligned yes positive (i:=i) (Nat.le_of_eq eq) _ (last ▸ right)
  rw [F.pos_add] at last
  have := Nat.mul_le_mul_left m yes.small
  omega

theorem overlap (yes : F.Yes R w L) (positive : 0<L) :
    min b F.hi < max a F.lo + m*g.d+2*g.d := by
  apply Nat.lt_of_not_ge
  intro size
  let p : Prior := ⟨max a F.lo,none⟩
  have note : p.out=max a F.lo := rfl
  have := yes.inner positive
  have := yes.small
  have := Nat.mul_le_mul_left m yes.small
  have top := yes.ceiling (p:=p) (by omega)
  have low := yes.out_le_input (p:=p)
  unfold Run.input at top low
  apply h.aligned yes positive (i:=F.entry R p)
  · apply yes.pos_le.mp
    change _≤F.stop R
    rw [F.pos_add]
    omega
  · omega
  · rw [F.pos_add]
    omega

theorem outside_right (yes : F.Yes R w L) (positive : 0<L)
    (width : a+m*g.d+2*g.d≤b) (wide : F.lo+m*g.d+2*g.d≤b) :
    F.hi<b := by
  have := h.overlap yes positive
  omega

theorem outside_left (yes : F.Yes R w L) (positive : 0<L)
    (width : a+m*g.d+2*g.d≤b) (wide : a+m*g.d+2*g.d≤F.hi) :
    a<F.lo := by
  have := h.overlap yes positive
  omega

theorem safe (K : Control R) (yes : F.Yes R w (2*K.pre)) (small : m≤g.period)
    (room : F.hi+m*g.d+g.d≤b) (inner : a+2*g.d≤F.hi) :
    Panel.Safe K w F := by
  intro G before support meets
  have := K.wide
  have := g.positive
  have := yes.ordered support (by omega) before
  have := support.offset
  have := support.small
  exact Nat.lt_of_lt_of_le (h.starts support (by omega) (by omega) (by omega)) small

end Bare
end
end GSH.Mixed.Geom
