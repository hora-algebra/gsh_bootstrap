module

public import GSH.Mixed.Geom.GuardCompare
public import GSH.Mixed.Geom.SmoothCommon

@[expose] public section

/-! A source in the interior of a high corridor sees a
literal prefix through the entire retained half-guard at
every actual continuation of its east arm. -/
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
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}
open GSH.Recall
variable {W : Cold.Almanac T R s C L D}
  {w' : Word α} {y' : Run α → Prior → D} {A' : Timeline T R s C L D}
  {k d e p₀ origin beginAt : Nat}


theorem InLane.long_guard (lane : InLane A K w y beginAt origin i)
    (flight : Flight P w s origin a)
    (bare : Bare R w a (a+g.G) (4000*g.base))
    (part : Fragment R w w' 0 (a+g.G)) (values : SameValues K w y y' 0 (a+g.G))
    (text : u=K.project w' T y') :
    SamePast A.text u (K.coord w a+Trial.reach g) := by
  let c := a+Trial.reach g
  let d := a+g.G-g.base
  have bounds := (lane.placed flight).fits
  change beginAt+8*g.G≤a ∧ a=a ∧ a≤beginAt+12*g.G at bounds
  have : c+4000*g.base*g.d+2*g.d≤d ∧ d+g.base≤a+g.G := by
    have := g.room
    have := g.thick
    have := Nat.le_mul_of_pos_right g.base g.positive
    unfold d c Trial.reach
    simp only [Nat.mul_assoc] at *
    omega
  have room := this
  have small : Trial.reach g≤g.G := by unfold Trial.reach;omega
  have straight := lane.corridor.straight lane.text
  have x := straight.fix a (by omega) (by omega)
  have z := straight.fix d (by unfold d;omega) (by unfold d;omega)
  have k := straight.fix c (by unfold c;omega) (by unfold c;omega)
  have fix : K.coord w a+Trial.reach g=K.coord w c := by unfold c at *;omega
  rw [lane.text,text,fix]
  exact bare.common P.covariant part values (by unfold c;omega) room.1 room.2 (by omega) T

end
end GSH.Mixed.Geom

