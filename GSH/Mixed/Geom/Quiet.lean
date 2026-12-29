module

public import GSH.Mixed.Geom.NoEarlier

@[expose] public section

/-! The only numerical fact needed in excluding an unintended
mate to the right. An extra arm, with a checked receiving age,
has no incidence against a tiny opposite. All ordinary arms
supply the same implication for free by the prefix test. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}

def Quiet (K : Control R) (F : Run α) (b : Nat) :=
  ∀ (u z : Nat), u≤2*g.d →
    K.kind ((u:Int)+F.rightAge R b+z*g.period).toNat=.passive

def QuietRight (K : Control R) (w : Word α) (b : Nat) :=
  ∀ F : Run α, F.Yes R w (2*K.pre) → F.lo≤b → b+40*K.C*F.q≤F.hi → Quiet K F b

namespace QuietRight

theorem ordinary (no : NoPrefix K w b) : QuietRight K w b :=
  fun _ yes lo hi => (Nat.not_le_of_gt (no.excludes yes lo) hi).elim

theorem extra (lit : F.Yes R w 0) (start : F.lo≤b) (endAt : b+2*g.d≤F.hi)
    (ok : Quiet K F b) : QuietRight K w b := by
  intro G yes lo hi
  have := K.margins
  have := Nat.le_mul_of_pos_right (40*K.C) yes.positive
  have eq := lit.unique yes (by omega)
  subst G
  exact ok

variable (safe : QuietRight K w b)
include safe

theorem short (yes : F.Yes R w (2*K.pre))
    (past : F.start R≤b) (tiny : b<F.start R+2*g.d) :
    K.kind (F.count R)=.passive := by
  apply Classical.byContradiction
  intro active
  have := K.late
  have := K.wide
  have := K.scales
  have := g.positive
  have := K.onset _ active
  have := Nat.mod_le (F.count R) g.period
  have := Nat.mul_le_mul_left (40*K.C) yes.small
  have := Nat.le_mul_of_pos_right (F.count R) yes.positive
  have := yes.inner (by omega)
  have := yes.offset
  have endAt : b+40*K.C*F.q≤F.hi := by
    have e : F.stop R=F.start R+F.count R*F.q := rfl
    rw [show 100*K.C*g.d=100*(K.C*g.d) by rw [Nat.mul_assoc]] at *
    rw [show 40*K.C*g.d=40*(K.C*g.d) by rw [Nat.mul_assoc]] at *
    omega
  have bound : 0≤F.leftAge R b ∧ F.leftAge R b≤2*g.d := by
    have pos := yes.support.primitive.1
    unfold Run.leftAge
    rw [Int.le_ediv_iff_mul_le pos,Int.zero_mul]
    have lt : ((b:Int)-F.start R)/F.q<2*g.d := by
      rw [Int.ediv_lt_iff_lt_mul pos]
      have n : 2*(g.d:Int)≤2*(g.d:Int)*F.q :=
        by simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left (show (1:Int)≤F.q by omega) (show 0≤2*(g.d:Int) by omega)
      omega
    omega
  have e := safe F yes (by omega) endAt (F.leftAge R b).toNat 0 (by omega)
  have := yes.split b
  simp only [Int.natCast_zero,Int.zero_mul] at e
  rw [show ((F.leftAge R b).toNat+(F.rightAge R b)+0).toNat=F.count R by omega] at e
  exact active e

theorem pad (good : B.Good K w)
    (tiny : B.x*B.run.q<2*g.d) (endAt : B.last R=b) :
    K.kind (B.run.count R)=.passive := by
  have := K.scales
  have := K.wide
  have := K.margins
  have := g.positive
  have := Nat.le_mul_of_pos_right B.x good.1.positive
  by_cases short : B.x+B.y<90*g.base
  · exact good.passive short
  have high := good.right_length
  have := good.bounds
  have := Nat.mul_le_mul_right B.run.q (show 40*K.C≤B.y by omega)
  have e := safe B.run good.1 (by omega) (by omega) B.x B.z (by omega)
  rw [←endAt,good.ages.2] at e
  rw [good.2]
  simpa only [←Int.natCast_mul,←Int.natCast_add,Int.toNat_natCast] using e

end QuietRight
end
end GSH.Mixed.Geom
