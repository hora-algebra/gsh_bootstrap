module

public import GSH.Mixed.Geom.SourceInterval
public import GSH.Orbit.Restrictions

@[expose] public section

/-! Instantiate the raw alignment controls with the circular
lamp construction. Both one-copy exclusions and the virtual
prefix exclusion apply at the actual physical raw coordinates. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


variable {a b c d l r q : Nat} {f : Line α} {G : Run α} {B : Group α}

structure Pins (K : Control R) where
  lamp : GSH.Orbit.Lamp α
  period : (K.Q₀:Int)=lamp.Q
  phase : R.phase=lamp.raw

namespace Pins
variable (P : Pins K)

include P in
theorem covariant : OffsetCovariant R := by
  intro q h _ p i
  rw [P.phase]
  exact P.lamp.covariant p i

theorem aligned (yes : F.Yes R w L) (gap : F.Aligned R x) :
    P.lamp.enters F.q F.f x := by
  have a := yes.aligned gap
  rw [P.phase,Int.emod_eq_of_lt (Int.natCast_nonneg _)
    (Int.ofNat_lt.mpr (P.lamp.range _ yes.positive)),
    P.lamp.raw_eq yes.support.primitive] at a
  exact a

def Legal (P : Pins K) (F : Run α) (x : Nat) :=
  K.Q₀<F.q → ∃ d, P.lamp.allowed F.q F.f x d

def Strong (P : Pins K) (F : Run α) (x : Nat) :=
  K.Q₀<F.q → P.lamp.thick F.f x

theorem permitted (yes : F.Yes R w L) (legal : P.Legal F x) :
    P.Strong F x := by
  intro large
  obtain ⟨d,e⟩ := legal large
  exact (P.lamp.permitted yes.support.primitive (by rw [←P.period];omega) e).2.2.1

theorem robust (yes : F.Yes R w L) (gap : F.Aligned R x) :
    P.Strong F x := by
  intro large
  exact (P.lamp.start_marker yes.support.primitive (by rw [←P.period];omega)
    (P.aligned yes gap)).bad

theorem no_left (good : B.Good K w) (atSeam : B.first R=a) (large : K.Q₀<B.run.q)
    (clean : P.lamp.clean (line R.letter w) a) : B.x=0 := by
  by_cases zero : B.x=0
  · exact zero
  have past := Nat.le_mul_of_pos_left B.run.q (show 0<B.x by omega)
  have aligned := P.aligned good.1 good.first_aligned
  have := good.bounds
  have := Group.Good.left_length B R
  rw [atSeam] at aligned
  exact (P.lamp.noWest (by rw [←P.period];exact Int.ofNat_lt.mpr large)
    good.1.support.primitive aligned
      (fun i lo hi => good.1.support.letters _ (by omega) (by omega)) clean).elim

theorem no_right (good : B.Good K w) (atSeam : B.last R=b) (large : K.Q₀<B.run.q)
    (reject : P.lamp.reject g.d 0 (line R.letter w) b) : B.y=0 := by
  by_cases zero : B.y=0
  · exact zero
  have future := Nat.le_mul_of_pos_left B.run.q (show 0<B.y by omega)
  have aligned := P.aligned good.1 good.last_aligned
  have := good.bounds
  have := good.right_length
  rw [atSeam] at aligned
  exact (P.lamp.noEast (by rw [←P.period];exact Int.ofNat_lt.mpr large)
    good.1.support.primitive aligned
      (fun i lo hi => good.1.support.letters _ (by omega) (by omega))
      (Int.ofNat_le.mpr good.1.small) reject).elim

theorem virtual (test : P.lamp.virtualPast g.d (line R.letter w) b)
    (yes : F.Yes R w L) (lo : F.lo≤b) (hi : b+5*g.d≤F.hi) :
    P.lamp.clean F.f b := by
  intro t present bound
  exact test ⟨F.f,_,t,⟨yes.support.primitive,Int.ofNat_le.mpr yes.small,
    fun i l r => yes.support.letters _ (by omega) (by omega)⟩,bound.1,bound.2,present⟩

end Pins
end
end GSH.Mixed.Geom
