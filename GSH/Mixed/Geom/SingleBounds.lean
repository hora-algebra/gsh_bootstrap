module

public import GSH.Mixed.Geom.Pair

@[expose] public section

/-!
A one-sided contact may be deep instead of near an output.
The exposed part of its own interval always remains long.
These lower bounds include a possible skipped erasure.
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

namespace Group
variable {B Q : Group α} {U Z : Panel K w T t}

theorem Sender.long (send : Sender K w B) (e : U.run=B.run) :
    (U.start:Int)+90*(g.base:Int)≤U.fromLeft B.y ∧ U.fromLeft B.y≤U.stop+3*(g.d:Int) := by
  have rem := send.good.either send.short U.prior
  have safe : U.erased≤B.z*g.period := by
    rw [Panel.erased,e]
    omega
  have le := Nat.mul_le_mul_right B.run.q safe
  rw [←e] at le
  have one := send.good.1.positive
  rw [←e] at one
  have n := Nat.le_mul_of_pos_right B.x one
  have left := Good.left_length B R
  have len := Good.length B R
  rw [←e] at left len
  have := U.raw_left send.good e
  have := U.advance
  have := U.relation
  have := U.enter
  have := U.frame.startTrim.isLt
  have := K.scales
  have := send.exposed
  have := U.geometry
  have upper : U.fromLeft B.y ≤ U.nominalStop := by
    unfold Panel.fromLeft
    have := Int.mul_nonneg (Int.natCast_nonneg B.y) (Int.natCast_nonneg U.run.q)
    omega
  omega

theorem Receiver.long (recv : Receiver K w Q) (e : Z.run=Q.run)
    (enter : Z.prior.out≤Q.first R) :
    Z.start≤Z.fromRight Q.x ∧ Z.fromRight Q.x+90*(g.base:Int)≤Z.stop := by
  have rem := recv.good.either recv.short Z.prior
  have safe : Z.erased≤Q.z*g.period := by
    rw [Panel.erased,e]
    omega
  have le := Nat.mul_le_mul_right Q.run.q safe
  rw [←e] at le
  have one := recv.good.1.positive
  rw [←e] at one
  have n := Nat.le_mul_of_pos_right Q.y one
  have right := recv.good.right_length
  have len := Good.length Q R
  rw [←e] at right len
  have := Z.raw_right e
  have := Z.advance
  have := Z.relation
  have := Z.leave
  have := Z.frame.endTrim.isLt
  have := K.scales
  have := recv.exposed
  have below : Z.first≤Q.first R := by
    rw [Panel.first,e]
    exact (recv.good.1.no_cross recv.good.first_aligned).mpr enter
  omega

end Group
end
end GSH.Mixed.Geom
