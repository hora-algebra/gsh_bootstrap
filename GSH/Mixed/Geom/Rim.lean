module

public import GSH.Mixed.Geom.Slide

@[expose] public section

/-! Corresponding maximal supports at a raw right cut.
The left endpoints need not correspond. The last aligned
endpoint and all signed right ages do correspond. -/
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

structure Rim (a b : Nat) (F G : Run α) : Prop where
  right : F.hi+b=G.hi+a
  period : F.q=G.q
  phase : G.f=shift F.f ((a:Int)-b)

namespace Rim
variable (pair : Rim a b F G)
include pair

theorem symm : Rim b a G F := by
  refine ⟨pair.right.symm,pair.period.symm,?_⟩
  funext i
  rw [pair.phase]
  unfold shift
  congr 1
  omega

variable (cov : OffsetCovariant R) (yes : F.Yes R w L)
include yes

theorem legal (ok : P.Legal F a) : P.Legal G b := by
  intro large
  rw [←pair.period] at large
  obtain ⟨d,good⟩ := ok large
  refine ⟨d,?_⟩
  rw [pair.phase,←pair.period,P.lamp.allowed_shift yes.support.primitive,
    Int.sub_add_cancel]
  exact good

omit yes pair in
theorem tail (yes : F.Yes R w L) (live : F.start R≤F.hi) :
    ((F.hi:Int)-R.phase F.q F.f)%F.q=(F.hi:Int)-F.stop R := by
  rw [Int.sub_emod,←yes.aligned (F.aligned_stop R),←Int.sub_emod]
  apply Int.emod_eq_of_lt
  all_goals
    have eq := Nat.mod_add_div (F.hi-F.start R) F.q
    rw [Nat.mul_comm F.q] at eq
    have := Nat.mod_lt (F.hi-F.start R) yes.positive
    change _ 
    unfold Run.stop Run.pos Run.count Raw.count
    unfold Run.start at *
    omega

include cov

theorem aligned : (R.phase F.q F.f:Int)%F.q =
    ((R.phase G.q G.f:Int)+((a:Int)-b))%F.q := by
  rw [pair.phase,←pair.period,Int.add_emod,cov yes.small yes.support.primitive,←Int.add_emod,
    Int.sub_add_cancel]

theorem letters : F.phase R=G.phase R := by
  funext i
  unfold Run.phase
  have eq := pair.aligned cov yes
  obtain ⟨n,delta⟩ := GSH.Mix.Residues.difference eq
  rw [delta,Int.add_right_comm,yes.support.primitive.2.1.all,
    Int.add_comm (R.phase G.q G.f:Int),Int.add_assoc,pair.phase]
  rfl

theorem stop (live : F.start R≤F.hi) (ok : G.Yes R w' e) (full : G.start R≤G.hi) :
    F.stop R+b=G.stop R+a := by
  have eq := tail yes live
  rw [Int.sub_emod,pair.aligned cov yes,←Int.sub_emod,
    show (F.hi:Int)-(R.phase G.q G.f+((a:Int)-b))=(G.hi:Int)-R.phase G.q G.f
      by have := pair.right;omega,pair.period,tail ok full] at eq
  have := pair.right
  omega

theorem age (live : F.start R≤F.hi) (ok : G.Yes R w' e) (full : G.start R≤G.hi) :
    F.rightAge R a=G.rightAge R b := by
  have := pair.stop cov yes live ok full
  unfold Run.rightAge
  rw [pair.period,show (a:Int)-F.stop R=(b:Int)-G.stop R by omega]

end Rim

theorem Slide.rim (u : Slide R w w' a b) (yes : F.Yes R w L)
    (start : F.lo≤a) (inside : a≤F.hi) :
    ∃ G, Rim a b F G ∧ G.Yes R w' 0 ∧ G.lo≤b := by
  have := yes.support.right
  let hi := F.hi-a+b
  let f := shift F.f ((a:Int)-b)
  have extent := u.extent
  have eq : F.hi+b=hi+a := by unfold hi;omega
  have full : Same b hi (line R.letter w') f := by
    intro i l r
    change _=F.f ((a:Int)-b+i)
    rw [←u.letter (i:=(a:Int)-b+i) (by omega) (by omega),yes.support.letters _ (by omega) (by omega)]
  obtain ⟨lo,before,actual,beginAt⟩ := Run.extend_left full
  let G : Run α := ⟨lo,hi,F.q,f⟩
  refine ⟨G,⟨eq,rfl,rfl⟩,⟨⟨?_,?_,yes.small,shifted_least yes.support.primitive _,
    actual,beginAt,?_⟩,Nat.zero_le _⟩,before⟩
  · change lo≤hi;omega
  · change hi≤w'.length;omega
  · change hi<w'.length → _
    intro near h
    apply yes.support.ends (by omega)
    rw [u.letter (j:=(hi:Int)) (by omega) (by omega),h]
    exact congrArg F.f (show (a:Int)-b+hi=(F.hi:Int) by omega)

end
end GSH.Mixed.Geom
