module

public import GSH.Mixed.Geom.LiteralSight

@[expose] public section

/-! Precise raw onset and lower support bounds for the first
ordinary prohibition. -/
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


theorem Run.Yes.raw_span (yes : F.Yes R w n) :
    F.hi<F.lo+(F.count R+2)*F.q := by
  have := yes.offset
  have := Nat.mod_lt (F.hi-F.start R) yes.positive
  have eq := Nat.mod_add_div (F.hi-F.start R) F.q
  rw [Nat.mul_comm F.q] at eq
  rw [Nat.add_mul]
  unfold Run.count Raw.count Run.start at *
  omega

theorem Run.Yes.thirty (yes : F.Yes R w n) (wide : F.lo+40*K.C*F.q≤F.hi) :
    30*K.C≤F.count R := by
  have := K.margins
  have := g.positive
  have := yes.raw_span
  apply Nat.le_of_not_gt
  intro small
  have := Nat.mul_le_mul_right F.q (show F.count R+2 ≤ 40*K.C by omega)
  omega

theorem InLane.start (lane : InLane A K w y beginAt origin i)
    (yes : F.Yes R w n) (live : origin≤F.hi) :
    origin<F.lo+2*s.δ := by
  obtain ⟨v,key,l,r⟩ := lane.raw_key
  have := lane.size_bound
  have := A.space.align
  have := A.space.room
  have early : v<F.lo :=
    Nat.lt_of_not_ge (fun h => yes.no_key A.space.align h (by omega) key)
  omega

theorem InLane.support (lane : InLane A K w y beginAt origin i)
    (h : LaneTrace R w origin i width target pitch f F)
    (near : width≤s.R) (long : i<target) :
    F.lo≤origin+s.R ∧ origin<F.lo+2*s.δ ∧ R.top (F.count R)<1000 ∧
    F.count R<1002*g.base ∧ F.hi<origin+g.G := by
  have := lane.band
  have := lane.size_bound
  have := g.thick
  have := h.near
  have := h.last
  exact ⟨by omega,lane.start h.run (by omega),lane.corridor.small h.run (by omega) (by omega),
    lane.corridor.count h.run (by omega) (by omega),
    (lane.inside h.run (by omega) (by omega)).2⟩

end
end GSH.Mixed.Geom
