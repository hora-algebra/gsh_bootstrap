module

public import GSH.Mixed.Geom.SamePhase

@[expose] public section

/-! Exact complementary rounded ages (8.1), including the
negative unit on a partial first copy. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b c q : Nat} {B : Group α} {P : Pins K}

namespace Run

def leftAge (F : Run α) (R : Raw α g) (a : Nat) : Int :=
  ((a:Int)-F.start R)/F.q

def rightAge (F : Run α) (R : Raw α g) (b : Nat) : Int :=
  -(((b:Int)-F.stop R)/F.q)

def remainder (F : Run α) (R : Raw α g) (a : Nat) : Int :=
  ((a:Int)-F.start R)%F.q

theorem Yes.remainder (h : F.Yes R w L) (a : Nat) :
    0≤F.remainder R a ∧ F.remainder R a<F.q ∧
    (a:Int)=F.start R+F.leftAge R a*F.q+F.remainder R a := by
  have pos := h.support.primitive.1
  have eq := Int.mul_ediv_add_emod ((a:Int)-F.start R) F.q
  rw [Int.mul_comm] at eq
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos,by
    unfold Run.remainder leftAge
    omega⟩

theorem Yes.split (h : F.Yes R w L) (a : Nat) :
    (F.count R:Int)=F.leftAge R a+F.rightAge R a := by
  have pos := h.support.primitive.1
  have e : (a:Int)-F.stop R=(a:Int)-F.start R+(-(F.count R:Int))*F.q := by
    rw [stop,Run.pos,Int.natCast_add,Int.natCast_mul,Int.neg_mul]
    omega
  unfold leftAge rightAge
  rw [e,Int.add_mul_ediv_right _ _ (by omega)]
  omega

theorem Yes.left_min (h : F.Yes R w L) (after : F.lo≤a) : -1≤F.leftAge R a := by
  have lo := h.offset
  have pos := h.support.primitive.1
  have e : (F.start R:Int)≤a+F.q := by omega
  unfold leftAge
  rw [Int.le_ediv_iff_mul_le pos,Int.neg_one_mul]
  omega

theorem Yes.right_min (h : F.Yes R w L) (live : 0<L) (before : b≤F.hi) :
    0≤F.rightAge R b := by
  have := h.inner live
  have pos := h.support.primitive.1
  have e : ((b:Int)-F.stop R)/F.q<1 := by
    rw [Int.ediv_lt_iff_lt_mul pos,Int.one_mul]
    omega
  unfold rightAge
  omega

theorem Yes.left_age (h : F.Yes R w L) (x : Nat) :
    F.leftAge R (F.pos R x)=x := by
  rw [leftAge,Run.pos,Int.natCast_add,Int.natCast_mul,Int.add_comm (F.start R:Int),Int.add_sub_cancel,
    Int.mul_ediv_cancel _ (Int.ne_of_gt h.support.primitive.1)]

end Run

theorem Group.Good.ages (ok : B.Good K w) :
    B.run.leftAge R (B.first R)=B.x ∧ B.run.rightAge R (B.last R)=B.y := by
  have := ok.1.left_age (B.x+B.z*g.period)
  have eq := ok.1.split (B.last R)
  have n := ok.2
  change B.run.leftAge R (B.last R)=_ at this
  exact ⟨ok.1.left_age _,by omega⟩

end
end GSH.Mixed.Geom
