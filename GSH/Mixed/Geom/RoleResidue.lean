module

public import GSH.Mixed.Geom.RoleRemainder

@[expose] public section

/-! Congruence of the two nominal starts. The terminal
translation is exact even when the lengths differ. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}

open GSH.Boundary
variable {a' b' : Nat}

namespace Crossing
variable (one : Crossing P U a b) (two : Crossing P U' a' b')
    (same : Slide R w w' b b')
    (kind : U.frame.kind=U'.frame.kind)
    (trim : K.trim (U.run.count R)=K.trim (U'.run.count R))

open GSH.Mix.Residues

variable {m : Int}

theorem erased_zero (U : Panel K w T t) (div : m∣(g.period:Int)) :
    (U.erased:Int)%m=0 := by
  obtain ⟨z,e⟩ := U.turns
  rw [e,Int.natCast_mul]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans div (Int.dvd_mul_left ..))

include one two same
theorem left_residue (div : m∣(g.period:Int))
    (res : (U.run.count R:Int)%m=(U'.run.count R:Int)%m) :
    U.nominalStart%m=(U'.nominalStart-((K.coord w' b':Int)-K.coord w b))%m := by
  have ss := one.endpoint two same
  have mm := congr_sub res ((erased_zero U div).trans (erased_zero U' div).symm)
  have ww := congr_mul (u:=(U.run.q:Int)) mm rfl
  conv at ww => rhs;rw [(edgeOf same one two).period]
  rw [←U.width,←U'.width] at ww
  have use := congr_sub (x:=(U.nominalStop:Int)) rfl ww
  rwa [show (U.nominalStop:Int)-((U.nominalStop:Int)-U.nominalStart)=U.nominalStart by omega,
    show (U.nominalStop:Int)-((U'.nominalStop:Int)-U'.nominalStart)=
      U'.nominalStart-((K.coord w' b':Int)-K.coord w b) by omega] at use

end Crossing
end
end GSH.Mixed.Geom

