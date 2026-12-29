module

public import GSH.Mixed.Geom.LaneFlight

@[expose] public section

/-! A directed gap is read from the terminal phase of the
actual run. The displacement equation suffices even when the
earlier support starts before the angular origin. -/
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

variable {z₀ : Int}

def directedAge (R : Raw α g) (pitch : Nat) (old : Line α) (target : Nat) (u : Int) :=
  -((u-target+residue R pitch old)/pitch)

def DirectedQuiet (K : Control R) (pitch : Nat) (old : Line α) (target : Nat) (u : Int) :=
  ∀ (x : Int) (z : Nat), -1≤x → x≤2*(K.pre:Int) →
    K.kind (x+directedAge R pitch old target u+z*g.period).toNat=.passive

namespace LaneTrace
variable (h : LaneTrace R w origin i width target pitch f F)
include h

theorem legal (pos : z₀+origin=i+(c:Int)) (κ : Int)
    (permit : P.lamp.Q<pitch → P.lamp.allowed pitch f z₀ κ) : P.Legal F c := by
  intro large
  have := h.period
  have := P.period
  have good := permit (by omega)
  have least : Least pitch f := by
    have e := shifted_least h.run.support.primitive ((origin:Int)-i)
    rw [h.period, h.phase,
      show shift (shift f ((i:Int)-origin)) ((origin:Int)-i)=f by
        funext x;rw [shift,shift];congr 1;omega] at e
    exact e
  refine ⟨κ,?_⟩
  rw [h.period,h.phase,P.lamp.allowed_shift least,show (i:Int)-origin+c=z₀ by omega]
  exact good

theorem stops (cov : OffsetCovariant R) (live : F.start R≤F.hi) :
    F.stop R+residue R pitch (shift f target)=F.hi := by
  have tail := Rim.tail h.run live
  have small := Int.emod_lt_of_pos ((F.hi:Int)-R.phase F.q F.f)
    h.run.support.primitive.1
  have m := Int.emod_nonneg ((F.hi:Int)-R.phase F.q F.f)
    (Int.ne_of_gt h.run.support.primitive.1)
  have e : residue R F.q (shift F.f F.hi)=F.hi-F.stop R :=
    cov.residue_eq h.run.small h.run.support.primitive (by omega)
      (by rw [show (F.hi:Int)-(F.hi-F.stop R:Nat)=F.stop R by omega]
          exact h.run.aligned (F.aligned_stop R))
  rw [h.period,h.position] at e
  omega

theorem age (cov : OffsetCovariant R) (live : F.start R≤F.hi)
    (pos : z₀+origin=i+(c:Int)) :
    F.rightAge R c=directedAge R pitch (shift f target) target z₀ := by
  have := h.stops cov live
  have := h.last
  rw [Run.rightAge,directedAge,h.period,show (c:Int)-F.stop R=
    z₀-target+residue R pitch (shift f target) by omega]

theorem quiet (cov : OffsetCovariant R) (before : F.lo≤c) (last : c+2*g.d≤F.hi)
    (pos : z₀+origin=i+(c:Int))
    (safe : DirectedQuiet K pitch (shift f target) target z₀) :
    SignedQuiet K F c := by
  have := h.run.offset
  have := h.run.small
  unfold SignedQuiet
  rw [h.age cov (by omega) pos]
  exact safe

end LaneTrace
end
end GSH.Mixed.Geom
