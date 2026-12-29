module

public import GSH.Mixed.Geom.WestPast

@[expose] public section

/-! Translation of an aligned maximal interval under a
change of the absolute origin. Both endpoints in a Twin
are exact, while the phases are represented by functions. -/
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

structure Twin (a b : Nat) (F G : Run α) : Prop where
  left : F.lo+b=G.lo+a
  right : F.hi+b=G.hi+a
  period : F.q=G.q
  phase : G.f=shift F.f ((a:Int)-b)

namespace Twin
variable (pair : Twin a b F G)
include pair

theorem symm : Twin b a G F := by
  refine ⟨pair.left.symm,pair.right.symm,pair.period.symm,?_⟩
  funext i
  rw [pair.phase]
  unfold shift
  congr 1
  omega

theorem unique (other : Twin a b F H) : G=H := by
  have := pair.left
  have := other.left
  have := pair.right
  have := other.right
  have := pair.period.symm.trans other.period
  have := pair.phase.trans other.phase.symm
  cases G;cases H
  simp only [Run.mk.injEq] at *
  exact ⟨by omega,by omega,by omega,by assumption⟩

variable (cov : OffsetCovariant R) (yes : F.Yes R w L)
include cov yes

theorem aligned : (R.phase F.q F.f:Int)%F.q =
    ((R.phase G.q G.f:Int)+((a:Int)-b))%F.q := by
  rw [pair.phase,←pair.period,Int.add_emod,cov yes.small yes.support.primitive,←Int.add_emod,
    Int.sub_add_cancel]

theorem starts : F.start R+b=G.start R+a := by
  have eq : ((R.phase F.q F.f:Int)-F.lo)%F.q=((R.phase G.q G.f:Int)-G.lo)%G.q := by
    rw [Int.sub_emod,pair.aligned cov yes,←Int.sub_emod,
      show ((R.phase G.q G.f:Int)+((a:Int)-b)-F.lo)=(R.phase G.q G.f:Int)-G.lo
        by have := pair.left;omega, pair.period]
  have := pair.left
  unfold Run.start Raw.first
  rw [eq]
  omega

theorem count : F.count R=G.count R := by
  have := pair.right
  have := pair.starts cov yes
  change (F.hi-F.start R)/F.q=(G.hi-G.start R)/G.q
  rw [pair.period,show F.hi-F.start R=G.hi-G.start R by omega]

theorem pos (i : Nat) : F.pos R i+b=G.pos R i+a := by
  have := pair.starts cov yes
  unfold Run.pos
  rw [pair.period]
  omega

theorem stop : F.stop R+b=G.stop R+a := by
  rw [Run.stop,Run.stop,pair.count cov yes]
  exact pair.pos cov yes _

theorem letters : F.phase R=G.phase R := by
  funext i
  unfold Run.phase
  have eq := pair.aligned cov yes
  obtain ⟨n,delta⟩ := GSH.Mix.Residues.difference eq
  rw [delta,Int.add_right_comm,yes.support.primitive.2.1.all,
    Int.add_comm (R.phase G.q G.f:Int),Int.add_assoc,pair.phase]
  rfl

end Twin
end
end GSH.Mixed.Geom
