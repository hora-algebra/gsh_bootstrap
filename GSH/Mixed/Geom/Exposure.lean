module

public import GSH.Mixed.Geom.ReceivingRamp

@[expose] public section

/-! Signed ages at a high seam. A non-long left exposure is
bounded by twice the allocated prefix, including the partial
first copy. The right uses a ceiling, so its smallness test
does not silently discard the last partial copy. -/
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

namespace Run.Yes
variable (yes : F.Yes R w L)
include yes

theorem west_lt (x : Nat) : F.leftAge R a<x ↔ a<F.pos R x := by
  have pos := yes.support.primitive.1
  rw [Run.leftAge,Int.ediv_lt_iff_lt_mul pos,←Int.natCast_mul,Run.pos]
  omega

theorem east_le (x : Nat) : F.rightAge R b≤x ↔ F.stop R≤b+x*F.q := by
  have pos := yes.support.primitive.1
  have e := Int.le_ediv_iff_mul_le (a:=-(x:Int)) (b:=(b:Int)-F.stop R) (c:=(F.q:Int)) pos
  rw [Int.neg_mul,←Int.natCast_mul] at e
  unfold Run.rightAge
  omega

theorem west_short (tiny : a<F.start R+x) : F.leftAge R a<x :=
  (yes.west_lt x).mpr (by unfold Run.pos;have := Nat.le_mul_of_pos_right x yes.positive;omega)

theorem east_long (pos : 0<L) (long : x<F.rightAge R b) : b+x*F.q<F.hi := by
  have := yes.inner pos
  have eq := yes.east_le (b:=b) x
  omega

end Run.Yes

theorem Incoming.limit (inc : Incoming K w a)
    (yes : F.Yes R w (2*K.pre)) (hi : a≤F.hi) :
    F.leftAge R a<2*(g.base:Int) := by
  have := (yes.west_lt _).mpr (inc.before yes hi)
  omega

theorem PriorShape.measure (test : PriorShape P w a) (yes : F.Yes R w (2*K.pre))
    (hi : a≤F.hi) :
    F.leftAge R a<2*(K.pre:Int) ∨ Shifted P w a F := by
  have := K.wide
  have := yes.offset
  cases test with
  | @ordinary s i ok key lo upper =>
    have late : i<F.lo := Nat.lt_of_not_ge (fun early => yes.no_key ok early (by omega) key)
    have := yes.west_short (a:=a) (x:=2*K.pre) (by omega)
    exact Or.inl (by omega)
  | @shifted G motion =>
    by_cases long : F.lo+2*g.d≤a
    · have := motion.live
      have := motion.past
      have := motion.support.offset
      have e := motion.support.unique yes (by omega)
      subst G
      exact Or.inr motion
    have := yes.west_short (a:=a) (x:=2*g.d) (by omega)
    exact Or.inl (by omega)

theorem NextShape.measure (test : NextShape P w b) (yes : F.Yes R w (2*K.pre))
    (lo : F.lo≤b) :
    F.rightAge R b≤40*(K.C:Int) ∨
    (b+2*g.d≤F.hi ∧ F.hi<b+1502*g.base*F.q ∧ P.Legal F b) := by
  have := K.wide
  have := g.positive
  have := K.margins
  by_cases short : F.rightAge R b≤40*(K.C:Int)
  · exact Or.inl short
  have big := yes.east_long (b:=b) (x:=40*K.C) (by omega) (by omega)
  have := Nat.le_mul_of_pos_right (40*K.C) yes.positive
  cases test with
  | ordinary no => have := no.excludes yes lo;omega
  | @extra G ok earlier later endAt legal =>
    have e := ok.unique yes (by omega)
    subst G
    exact Or.inr ⟨later,endAt,legal⟩

end
end GSH.Mixed.Geom
