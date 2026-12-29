module

public import GSH.Mixed.Geom.RoleRemainder

@[expose] public section

/-! Aligned central outputs have identical full subsequent
syntax. The proof includes intervening passive declarations
and truncated guards, even if several share the same gap. -/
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
    (trim : U.frame.endTrim=U'.frame.endTrim)

include one two same

include trim
theorem remainder_of_trim (old : U.Actual y) (new : U'.Actual y')
    (values : Copies K w w' b b' y y') :
    U.rest=U'.rest := by
  obtain ⟨_,_,left⟩ := old
  obtain ⟨_,_,right⟩ := new
  have date : U.date+b'=U'.date+b := by
    have a := U.leave
    rw [trim] at a
    have := U'.leave
    have := (edgeOf same one two).stop
    omega
  have past : Previous b b' (U.run.after K w U.prior) (U'.run.after K w' U'.prior) :=
    ⟨date,_,_,rfl,rfl,(edgeOf same one two).stop⟩
  rw [left.following,right.following]
  apply (one.batch two same left right).text same values past left.rest
  change b≤U.date
  have := U.leave
  have := U.frame.endTrim.isLt
  have := (edgeOf same one two).wide
  omega

end Crossing
end
end GSH.Mixed.Geom


