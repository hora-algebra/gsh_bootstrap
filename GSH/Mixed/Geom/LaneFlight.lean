module

public import GSH.Mixed.Geom.LaneTrace

@[expose] public section

/-! Construction of the ordinary, short extra, and deep
flights. All geometric constraints apart from the signed
numerical phase follow from the actual probe and displacement. -/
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

namespace InLane
variable (lane : InLane A K w y beginAt origin i)
include lane

theorem no_prefix (early : origin≤c) (late : c≤origin+100*s.R)
    (empty : NoPrefix K (letters A.text) (K.coord w c)) :
    NoPrefix K w c := by
  have := lane.band
  have := lane.size_bound
  have := K.late
  have := Nat.mul_le_mul_right g.d (show 40*K.C≤100*K.C by omega)
  exact (lane.corridor.review lane.text (i:=c) (n:=40*K.C*g.d)
    (by omega) (by omega)).symm.empty (Nat.le_refl _) empty

theorem short (early : origin+seamMargin K≤c) (late : c≤origin+100*s.R)
    (empty : NoPrefix K (letters A.text) (K.coord w c)) :
    Flight P w s origin c := by
  have h := lane.no_prefix (by omega) late empty
  exact ⟨early,.inl late,.ordinary h,SignedRight.ordinary h⟩

theorem extra (early : origin+seamMargin K≤c) (late : c≤origin+100*s.R)
    (yes : F.Yes R w 0) (start : F.lo≤c) (last : c+2*g.d≤F.hi)
    (legal : P.Legal F c) (safe : SignedQuiet K F c) :
    Flight P w s origin c := by
  have := g.positive
  have := (lane.inside yes (by omega) (by omega)).1
  have := Nat.mul_le_mul_right F.q (show 1004*g.base≤1502*g.base by omega)
  exact ⟨early,.inl late,.extra yes start last (by omega) legal,
    SignedRight.extra yes start last safe⟩

theorem shifted (early : origin+seamMargin K≤c) (late : c≤origin+g.base*F.q)
    (yes : F.Yes R w 0) (begin : F.lo≤origin+100*s.R)
    (start : F.lo+2*K.pre+2*g.d≤c) (last : c+2*g.d≤F.hi)
    (legal : P.Legal F c) (safe : SignedQuiet K F c) :
    Flight P w s origin c := by
  have len' := g.positive
  have sz := K.margins
  have := Nat.le_mul_of_pos_right g.base yes.positive
  have := (lane.inside yes begin (by omega)).1
  have := Nat.mul_le_mul_right F.q (show 1004*g.base≤1502*g.base by omega)
  refine ⟨early,.inr ⟨F,?_,start,begin⟩,
    .extra yes (by omega) last (by omega) legal,
    SignedRight.extra yes (by omega) last safe⟩
  obtain ⟨j,key,l,_⟩ := lane.sweep (x:=0) (Nat.zero_le _)
  have := key.reach
  have := yes.offset
  have := yes.small
  have first : j<F.lo := Nat.lt_of_not_ge (fun h =>
    yes.no_key key.align h (by omega) key.key)
  refine ⟨Run.support_size yes.support (by omega),by omega,by omega,?_,legal⟩
  rw [Run.pos,Nat.mul_assoc]
  omega

end InLane
end
end GSH.Mixed.Geom
