module

public import GSH.Mixed.Geom.PendingRead

@[expose] public section

/-! Literal prefix persistence through any key. The region
after that key up to the cut has the weaker semantic agreement. -/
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

theorem Control.interval_snoc (T : Action α M V) (y : Run α → Prior → D)
    (lo : (K.next w p l).out≤a) (hi : a≤b) :
    K.interval w T y p l b=K.interval w T y p l a++plain (part w a b) := by
  rw [Control.interval,Control.interval,List.append_assoc,←plain_append,part_append _ lo hi]

namespace Departure
variable (dep : Departure P w t T n a c) (text : t=K.project w T y)
include dep text

theorem classify :
    SamePast t (K.westTape w a T y) c ∨
      ∃ U : Panel K w T t, PendingPanel P U y n a c := by
  have len : c≤(Tape.letters (K.westTape w a T y)).length :=
    Nat.le_of_eq (dep.balance.length T y).symm
  obtain ⟨r,pos,late⟩ := K.closed_prefix w a
  cases r with
  | nil =>
    rw [List.append_nil] at pos
    left
    refine ⟨_,plain (part w a w.length),[],?_,(List.append_nil _).symm,len⟩
    rw [text,Control.project,pos]
    exact Control.interval_snoc T y (K.closed_cut w a) dep.balance.live
  | cons F r =>
    obtain ⟨U,here,eq⟩ := Panel.at_list text pos
    by_cases left : a≤U.first
    · have e : U.left=K.westTape w a T y++plain (part w a U.first) := by
        have step : U.left=K.interval w T y .first (K.closedRuns w a) U.first := by
          rw [here.preceding,Control.before,Panel.first,here.fromPrior]
        rw [step]
        exact Control.interval_snoc T y (K.closed_cut w a) left
      left
      refine ⟨_,plain (part w a U.first)++U.frame.emit++U.rest,[],?_,(List.append_nil _).symm,len⟩
      exact U.text.trans (by rw [e,List.append_assoc,List.append_assoc,List.append_assoc];rfl)
    right
    exact ⟨U,dep,⟨r,here⟩,by rw [eq];exact late _ List.mem_cons_self,by omega⟩

theorem smooth (guard : n+2*g.base*g.d≤a) (far : x+seamMargin K≤c) :
    Smooth R.letter t (K.westTape w a T y) x := by
  rcases dep.classify text with full|⟨U,h⟩
  · exact (full.shorter (by omega)).smooth _
  exact h.smooth guard far

theorem past (aligned : s.g=g.d+1) (key : rawKey R w s i)
    (right : i+20*s.g≤a) (early : j+a≤c+i) :
    SamePast t (K.westTape w a T y) j := by
  rcases dep.classify text with full|⟨U,h⟩
  · exact full.shorter (by omega)
  have := h.left
  have := h.reaches
  have := U.enter
  have := U.ok.run.offset
  have stop : i<U.run.lo := Nat.lt_of_not_ge (fun lo => U.ok.run.no_key aligned lo (by omega) key)
  refine ⟨U.left,U.frame.emit++U.rest,_,U.text.trans (List.append_assoc ..),h.eq,?_⟩
  change j≤U.start
  omega

theorem clipped (guard : n+2*g.base*g.d≤a) (far : x+seamMargin K≤c) :
    Smooth R.letter t (K.westTape (w.take a) a T y) x ∧
      headAt (K.westTape (w.take a) a T y)=c := by
  have := Nat.le_mul_of_pos_right (2*g.base) g.positive
  rw [←(dep.shape.sight dep.balance.live dep.guard (by omega)).clipped]
  exact ⟨dep.smooth text guard far,dep.balance.length T y⟩

end Departure
end
end GSH.Mixed.Geom
