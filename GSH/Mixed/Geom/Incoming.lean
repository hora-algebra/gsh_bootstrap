module

public import GSH.Mixed.Geom.EntryGuard

@[expose] public section

/-!
The raw sending exposure at a high contact. A short unshifted
arm supplies a key. A shifted arm supplies its actual maximal
support through the seam, with at least two d letters before it.
There is no requirement on the intrinsic status of that support.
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

variable {l r : List (Run α)} {a b : Nat} {B : Group α}

inductive Incoming (K : Control R) (w : Word α) (a : Nat) : Prop where
  | ordinary {s : GSH.Sites.Scale} {i : Nat} :
      s.g=g.d+1 → rawKey R w s i → a+2*g.d≤i+2*K.pre → i+20*s.g≤a → Incoming K w a
  | shifted {F : Run α} :
      F.Yes R w (2*K.pre) → F.lo+2*g.d≤a → a≤F.hi →
      a<F.pos R (2*g.base) → Incoming K w a

namespace Incoming
variable (inc : Incoming K w a) (h : B.Good K w) (seam : B.first R=a)
include inc h seam

theorem age : B.x<2*g.base := by
  have := K.margins
  have := K.scales
  have := h.bounds
  have len := Group.Good.left_length B R
  have := Nat.le_mul_of_pos_right B.x h.1.positive
  cases inc with
  | @ordinary s i align key left right =>
    have tooEarly : i<B.run.lo :=
      Nat.lt_of_not_ge (fun e => h.1.no_key align e (by omega) key)
    omega
  | @shifted F f left right upper =>
    by_cases early : B.run.lo+2*g.d≤a
    · have eq := f.unique h.1 (by omega)
      subst F
      rw [←seam] at upper
      exact Nat.lt_of_not_ge (fun t => Nat.not_le_of_gt upper (Run.pos_mono t))
    · omega

theorem crossed (pos : K.runs w=l++B.run::r) :
    (K.next w .first l).out≤B.first R := by
  have := K.margins
  have := K.scales
  have := h.bounds
  cases inc with
  | ordinary align key left right => exact Group.unshifted h pos align key (by omega) (by omega)
  | @shifted F f left right upper =>
    by_cases early : B.run.lo+2*g.d≤a
    · apply Nat.le_of_not_gt
      intro crosses
      obtain ⟨_,_,_,ready,before,_,_,beyond,_⟩ := Group.previous h pos crosses
      have := ready.run.ordered h.1 (by omega) before
      omega
    · have before : F.Before B.run := by unfold Run.Before;omega
      have := f.ordered h.1 (by omega) before
      have big : F.stop R<F.pos R (2*g.base+2*g.d) := by
        have := f.inner (by have := g.positive;omega)
        have := Nat.le_mul_of_pos_right (2*g.d) f.positive
        rw [F.pos_add]
        omega
      have count : F.count R<2*g.base+2*g.d :=
        Nat.lt_of_not_ge (fun t => Nat.not_le_of_gt big (Run.pos_mono t))
      have passive : K.kind (F.count R)=.passive := by
        apply Classical.byContradiction
        intro nonempty
        have := K.onset _ nonempty
        have := Nat.mod_le (F.count R) g.period
        have := g.positive
        omega
      exact Group.shifted h pos f (by omega) (by omega) (by omega) passive

end Incoming
end
end GSH.Mixed.Geom
