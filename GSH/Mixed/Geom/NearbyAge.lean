module

public import GSH.Mixed.Geom.Seated

@[expose] public section

/-! Exact signed ages for short displacements. The same
negative unit is retained until the clock has been consulted. -/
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


theorem Run.Yes.nonnegative (yes : F.Yes R w n) (lo : F.lo≤c) (hi : c+2*g.d≤F.hi) :
    0≤F.rightAge R c := by
  have := yes.offset
  have := yes.small
  have eq := Rim.tail yes (by omega)
  have := Int.emod_lt_of_pos ((F.hi:Int)-R.phase F.q F.f) yes.support.primitive.1
  have under : ((c:Int)-F.stop R)/F.q<1 := by
    rw [Int.ediv_lt_iff_lt_mul yes.support.primitive.1,Int.one_mul]
    omega
  unfold Run.rightAge
  omega

theorem InLane.signed (lane : InLane A K w y beginAt origin i)
    (yes : F.Yes R w n) (start : F.lo≤c) (last : c+2*g.d≤F.hi)
    (early : origin≤c) (near : c≤origin+100*s.R) :
    -1≤F.leftAge R c ∧ F.leftAge R c≤2*(K.pre:Int) ∧
    0≤F.rightAge R c ∧ F.rightAge R c≤1500*(g.base:Int) := by
  obtain ⟨j,key,l,r⟩ := lane.sweep (x:=100*s.R) (Nat.le_refl _)
  have := g.positive
  have := yes.offset
  have first : j<F.lo := Nat.lt_of_not_ge (fun k =>
    yes.no_key key.align k (by omega) key.key)
  have lt := yes.left_min start
  have count := lane.corridor.count yes
    (by have := lane.size_bound;have := lane.band;omega)
    (by have := lane.band;omega)
  have := yes.split c
  refine ⟨lt,?_,yes.nonnegative start last,by omega⟩
  have e := yes.support.primitive.1
  have high : ((c:Int)-F.start R)/F.q<2*(K.pre:Int)+1 := by
    rw [Int.ediv_lt_iff_lt_mul e]
    have m := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤F.q by omega)
      (show (0:Int)≤2*K.pre+1 by omega)
    rw [Int.mul_one] at m
    omega
  unfold Run.leftAge
  omega

def localCut (origin i : Nat) (z : Int) := origin+(z-i).toNat

theorem local_eq (origin : Nat) {z : Int} (start : i≤z) :
    z+origin=(i:Int)+localCut origin i z := by unfold localCut;omega

end
end GSH.Mixed.Geom
