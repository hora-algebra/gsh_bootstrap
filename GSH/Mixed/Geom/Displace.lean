module

public import GSH.Mixed.Geom.Canonical

@[expose] public section

/-! The natural quotient of all raw gaps by the deleted letter intervals.
Unlike a contact representative, this coordinate always lies on the
retained tape. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


variable {l r : List (Run α)} {y : Run α → Prior → D}
namespace Control

def drift (K : Control R) (w : Word α) (x : Nat) : Prior → List (Run α) → Nat
  | _, [] => 0
  | p,F::l =>
      min ((F.plan K w p).del K * F.q) (x-F.input R p)
        + drift K w x (F.after K w p) l

def coord (K : Control R) (w : Word α) (x : Nat) :=
  x-K.drift w x .first (K.runs w)

theorem drift_append (K : Control R) (w : Word α) (x : Nat) (p : Prior) (l r : List (Run α)) :
    K.drift w x p (l++r) = K.drift w x p l + K.drift w x (K.next w p l) r := by
  induction l generalizing p with
  | nil => simp [drift,next]
  | cons A l ih => simp only [List.cons_append,drift,next,ih,Nat.add_assoc]

namespace Valid
variable (h : K.Valid w p l)
include h

theorem drift_zero (early : x ≤ p.out) : K.drift w x p l = 0 := by
  induction h with
  | nil => rfl
  | @cons p F l a b ih =>
    have := a.early
    have later : x≤(F.after K w p).out := by change x≤F.output K w p;omega
    rw [drift,ih later]
    omega

theorem drift_loss (late : (K.next w p l).out ≤ x) :
    K.drift w x p l = K.loss w p l := by
  induction h with
  | nil => rfl
  | @cons p F l a b ih =>
    have : F.output K w p ≤ x := Nat.le_trans b.increasing late
    have := a.early
    have := a.erase_length
    rw [drift,loss,ih late]
    omega

theorem drift_bounded (x : Nat) : K.drift w x p l ≤ x-p.out := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons p F l a b ih =>
    have := a.early
    have := a.erase_length
    change K.drift w x (F.after K w p) l ≤ x-F.output K w p at ih
    rw [drift]
    omega

theorem drift_mono (early : i≤j) :
    K.drift w i p l ≤ K.drift w j p l ∧
    K.drift w j p l+i ≤ K.drift w i p l+j := by
  induction h with
  | nil => simp [drift,early]
  | @cons p F l a b ih =>
    rw [drift,drift]
    have := a.early
    have := a.erase_length
    have d := b.drift_bounded j
    change K.drift w j (F.after K w p) l ≤ j-F.output K w p at d
    omega

end Valid

theorem coord_add (K : Control R) (w : Word α) (x : Nat) :
    K.coord w x + K.drift w x .first (K.runs w) = x := by
  have := (K.run_valid w).drift_bounded x
  unfold coord
  omega

theorem coord_mono (K : Control R) (w : Word α) (early : i≤j) :
    K.coord w i ≤ K.coord w j ∧ K.coord w j+i ≤ K.coord w i+j := by
  have := (K.run_valid w).drift_mono early
  have := K.coord_add w i
  have := K.coord_add w j
  omega

end Control
end
end GSH.Mixed.Geom
