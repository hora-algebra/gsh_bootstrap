module

public import GSH.Mixed.Geom.Smooth

@[expose] public section

/-! Distances to both ends of the first unresolved panel.
The passive case needs the three-copy right trim. Active
panels give the stronger bound by their retained length. -/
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

structure PendingPanel (P : Pins K) (U : Panel K w T t)
    (y : Run α → Prior → D) (n a c : Nat) : Prop where
  departure : Departure P w t T n a c
  first : ∃ r, U.At y (K.closedRuns w a) r
  reaches : a≤U.run.hi
  past : U.first<a

namespace PendingPanel
variable (h : PendingPanel P U y n a c)
include h

theorem left : U.start+a=c+U.first := by
  obtain ⟨r,here⟩ := h.first
  have := here.shift
  have := h.departure.balance.place
  omega

theorem early : a<U.first+2*g.base*U.run.q := by
  have := h.departure.shape.incoming.before U.ok.run h.reaches
  have := U.enter
  unfold Run.pos at *
  omega

theorem room (guard : n+2*g.base*g.d≤a) : n<U.first := by
  have := Nat.mul_le_mul_left (2*g.base) U.ok.run.small
  have := h.early
  omega

theorem late : c≤U.stop+4*g.d := by
  obtain ⟨r,here⟩ := h.first
  have bound := h.departure.balance.first _ _ here.split U.prior
  change a+U.erased*U.run.q≤U.run.hi at bound
  have := h.departure.balance.place
  have := here.shift
  have := U.point
  have := U.geometry
  have := U.ok.run.small
  omega

theorem active (live : U.frame.kind≠.passive) : c≤U.stop := by
  have large := Nat.mul_le_mul_right U.run.q (U.ok.good.retained live).1
  have bound : 80*g.base*U.run.q≤U.frame.writing.length := by
    rw [Frame.writing_length,Panel.frame,U.ok.frame_q]
    exact large
  have := h.early
  have := h.left
  have := Nat.mul_le_mul_right U.run.q (show 2*g.base≤80*g.base by omega)
  change _≤U.start+U.frame.writing.length
  omega

theorem eq :
    K.westTape w a T y=U.left++plain (part w U.first a) := by
  obtain ⟨r,here⟩ := h.first
  have lo := U.ok.early.1
  change U.prior.out≤U.first at lo
  rw [here.fromPrior] at lo
  have e : U.left=K.interval w T y .first (K.closedRuns w a) U.first := by
    rw [here.preceding,Control.before,Panel.first,here.fromPrior]
  rw [e,Control.westTape,Control.interval,Control.interval,
    List.append_assoc,←plain_append,part_append _ lo (Nat.le_of_lt h.past)]

end PendingPanel
end
end GSH.Mixed.Geom
