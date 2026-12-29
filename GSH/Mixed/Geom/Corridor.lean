module

public import GSH.Mixed.Geom.Offers
public import GSH.Mixed.Geom.TrialHigh

@[expose] public section

/-! A high offered window is retained linearly, including
the parts occupied by active soft frames. There is no hard
closure or bulky support in its open interior. -/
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


def Corridor (R : Raw α g) (w : Word α) (a b : Nat) :=
  b≤w.length ∧ ∀ A, A∈(R.layout w).barriers → A.hi≤a ∨ b≤A.lo

theorem high_corridor (h : (R.layout w).Offers (.high a)) :
    Corridor R w a (a+20*g.G) := h

namespace Corridor
variable (h : Corridor R w a b)
include h

theorem small (yes : F.Yes R w L) (lo : F.lo<b) (hi : a<F.hi) :
    R.top (F.count R)<1000 := by
  apply Nat.lt_of_not_ge
  intro large
  let A : Barrier := ⟨true,F.lo,F.hi⟩
  have mem := (R.mem w A).mpr ⟨F.q,F.f,yes.support,Nat.le_trans (by decide) large,
    ⟨fun _ => large,fun _ => rfl⟩,by simp [A]⟩
  rcases h.2 _ mem with l|r
  · exact Nat.not_le_of_gt hi l
  exact Nat.not_le_of_gt lo r

theorem soft (yes : F.Yes R w L) (lo : F.lo<b) (hi : a<F.hi) (K : Control R) :
    (K.kind (F.count R)).hard=false := by
  apply Bool.eq_false_iff.mpr
  intro hard
  have hit := K.hards _ hard
  let A : Barrier := ⟨false,F.lo,F.hi⟩
  have live := (K.agrees yes.support hit).mpr hard
  have small := h.small yes lo hi
  have mem := (R.mem w A).mpr ⟨F.q,F.f,yes.support,hit,
    ⟨by simp [A],fun large => (Nat.not_le_of_gt small large).elim⟩,fun _ => live⟩
  rcases h.2 _ mem with l|r
  · exact Nat.not_le_of_gt hi l
  exact Nat.not_le_of_gt lo r

theorem count (yes : F.Yes R w L) (lo : F.lo<b) (hi : a<F.hi) :
    F.count R<1002*g.base := by
  have := h.small yes lo hi
  have := Nat.mul_le_mul_right g.base (show R.top (F.count R)+2≤1002 by omega)
  have := R.upper (F.count R)
  omega

theorem zero (lo : U.run.lo<b) (hi : a<U.run.hi) : U.erased=0 := by
  have := h.count U.ok.run lo hi
  have := K.scales
  exact Plan.del_lt (show U.run.count R<g.period by omega)

theorem read (text : t=K.project w T y) (lo : a≤x) (hi : x<b) : K.Read w t x := by
  rcases Control.progress text (Nat.lt_of_lt_of_le hi h.1) with e|⟨B,_,l,r⟩
  · exact e
  have first := B.enter
  have := B.ok.run.offset
  have adv := B.advance
  have date : B.edge≤B.date := B.ok.early.2.2.1
  have := B.leave
  have := B.ok.inner
  rw [h.zero (U:=B) (by omega) (by omega),Nat.zero_mul] at adv
  omega

theorem straight (text : t=K.project w T y) : Straight K w a b := by
  refine ⟨h.1,?_⟩
  intro i first last
  induction first with
  | refl => rfl
  | @step j le ih =>
    rw [(h.read text le last).1]
    have := ih (by omega)
    omega

end Corridor
end
end GSH.Mixed.Geom
