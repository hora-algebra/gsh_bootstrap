module

public import GSH.Mixed.Geom.NearSeats

@[expose] public section

/-! The upper margin on a positive displacement uses the
actual aligned left age. This also covers long arms with
an age between one and two base units. -/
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

variable {beginAt origin target width pitch len : Nat} {f : Line α}


theorem Run.Yes.advanced (yes : F.Yes R w n)
    (low : 8*(K.C:Int)≤F.leftAge R c) (high : F.leftAge R c<2*(g.base:Int)) :
    F.lo+8*K.C≤c ∧ c<F.pos R (2*g.base) := by
  rw [Run.leftAge,Int.le_ediv_iff_mul_le yes.support.primitive.1] at low
  rw [Run.leftAge,Int.ediv_lt_iff_lt_mul yes.support.primitive.1] at high
  have := Int.mul_le_mul_of_nonneg_left (show 1≤(F.q:Int) by have := yes.positive;omega)
    (show (0:Int)≤8*K.C by omega)
  rw [Int.mul_one] at this
  have := yes.offset
  constructor
  · omega
  apply Int.ofNat_lt.mp
  rw [Run.pos,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,
    show ((2:Nat):Int)=2 by rfl]
  omega

theorem InLane.climb (lane : InLane A K w y beginAt origin i)
    (yes : F.Yes R w 0) (begin : F.lo≤origin+100*s.R)
    (atOrAfter : origin≤c) (last : c+2*g.d≤F.hi)
    (low : 8*(K.C:Int)≤F.leftAge R c) (high : F.leftAge R c<2*(g.base:Int))
    (legal : P.Legal F c) (safe : SignedQuiet K F c) :
    Flight P w s origin c ∧ Interior R w F c := by
  have := g.positive
  have := K.margins
  have := lane.width
  have := lane.small
  have := lane.size_bound
  have := yes.offset
  have := yes.small
  have := lane.start yes (by omega)
  have := (lane.inside yes begin (by omega)).1
  have := Nat.mul_le_mul_right F.q (show 1004*g.base≤1502*g.base by omega)
  obtain ⟨wide,early⟩ := yes.advanced low high
  have arm : Shifted P w c F :=
    ⟨Run.support_size yes.support (by omega),by omega,by omega,early,legal⟩
  exact ⟨⟨by omega,.inr ⟨F,arm,by omega,begin⟩,
    .extra yes (by omega) last (by omega) legal,
    SignedRight.extra yes (by omega) last safe⟩,yes,by omega,last⟩

end
end GSH.Mixed.Geom
