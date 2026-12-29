module

public import GSH.Mixed.Geom.Exposure

@[expose] public section

/-! Numerical obligations of an extra right, on exactly the
long checked phase, against signed short left extensions. -/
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

def SignedQuiet (K : Control R) (F : Run α) (b : Nat) :=
  ∀ (x : Int) (z : Nat), -1≤x → x≤2*(K.pre:Int) →
    K.kind (x+F.rightAge R b+z*g.period).toNat=.passive

def SignedRight (K : Control R) (w : Word α) (b : Nat) :=
  ∀ F : Run α, F.Yes R w (2*K.pre) → F.lo≤b → b+40*K.C*F.q≤F.hi → SignedQuiet K F b

namespace SignedRight

theorem ordinary (no : NoPrefix K w b) : SignedRight K w b :=
  fun _ yes lo hi => (Nat.not_le_of_gt (no.excludes yes lo) hi).elim

theorem extra (lit : F.Yes R w 0) (start : F.lo≤b) (endAt : b+2*g.d≤F.hi)
    (ok : SignedQuiet K F b) : SignedRight K w b := by
  intro G yes lo hi
  have := K.margins
  have := Nat.le_mul_of_pos_right (40*K.C) yes.positive
  have eq := lit.unique yes (by omega)
  subst G
  exact ok

theorem quiet (safe : SignedRight K w b) : QuietRight K w b := by
  intro F yes lo hi u z short
  have := K.wide
  exact safe F yes lo hi u z (by omega) (by omega)

end SignedRight

structure Exposed (K : Control R) (w : Word α) (F : Run α) (a b : Nat) : Prop where
  trueRun : F.Yes R w (2*K.pre)
  before : F.lo≤a
  order : a≤b
  after : b≤F.hi
  count : ∃ z : Nat, z*g.period≤F.count R ∧
    (F.count R:Int)=F.leftAge R a+F.rightAge R b+z*g.period

theorem Run.Yes.exposed (yes : F.Yes R w (2*K.pre)) (lo : F.lo≤a) (hi : a≤F.hi) :
    Exposed K w F a a :=
  ⟨yes,lo,Nat.le_refl _,hi,0,by simp,by simpa using yes.split a⟩

theorem Group.Good.exposed (good : B.Good K w) :
    Exposed K w B.run (B.first R) (B.last R) := by
  have := good.bounds
  have := good.2
  exact ⟨good.1,by omega,by omega,by omega,B.z,by omega,by rw [good.ages.1,good.ages.2];omega⟩

namespace Exposed
variable (seam : Exposed K w F a b) (active : K.kind (F.count R)≠.passive)
include seam active

theorem huge : 90*(g.base:Int)≤F.leftAge R a+F.rightAge R b := by
  obtain ⟨z,short,e⟩ := seam.count
  have eq : F.count R=(F.count R-z*g.period)+z*g.period := by omega
  have big := K.onset _ active
  conv at big => rhs; rw [eq,Nat.add_mul_mod_self_right]
  have := Nat.mod_le (F.count R-z*g.period) g.period
  omega

theorem long (bound : F.leftAge R a<2*(g.base:Int)) :
    88*(g.base:Int)<F.rightAge R b ∧ b+40*K.C*F.q<F.hi := by
  have := seam.huge active
  have := K.margins
  have := K.wide
  have := g.positive
  exact ⟨by omega,seam.trueRun.east_long (by omega) (by omega)⟩

theorem armed (safe : SignedRight K w b) :
    2*(K.pre:Int)<F.leftAge R a := by
  have := K.margins
  have := K.wide
  have := g.positive
  apply Int.lt_of_not_ge
  intro low
  obtain ⟨z,_,eq⟩ := seam.count
  have len := (seam.long active (by omega)).2
  have := seam.before
  have := seam.order
  have off := safe F seam.trueRun (by omega) (by omega)
    _ z (seam.trueRun.left_min seam.before) low
  rw [←eq,Int.toNat_natCast] at off
  exact active off

end Exposed
end
end GSH.Mixed.Geom
