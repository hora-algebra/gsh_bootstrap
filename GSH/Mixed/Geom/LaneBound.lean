module

public import GSH.Mixed.Geom.WinningFlight
public import GSH.Periods.Probe

@[expose] public section

/-! Physical size bounds and literal synchronization in the
central band, including every first break from a short probe. -/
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

theorem Corridor.natural (h : Corridor R w a b)
    (yes : F.Yes R w n) (lo : F.lo<b) (hi : a<F.hi) :
    F.hi<F.lo+1004*g.base*F.q := by
  have := h.count yes lo hi
  have := yes.offset
  have : F.hi-F.start R<(1002*g.base)*F.q :=
    (Nat.div_lt_iff_lt_mul yes.positive).mp (h.count yes lo hi)
  have := Nat.le_mul_of_pos_left F.q (show 0<g.base by have := g.thick;omega)
  rw [Nat.mul_assoc] at *
  omega

namespace InLane
variable (lane : InLane A K w y beginAt origin i)
include lane

theorem raw_at (pos : origin≤x) (endAt : x≤origin+g.G) :
    K.coord w x+origin=i+x ∧ observed T R A.text (K.coord w x)=(line R.letter w x,none) := by
  have := lane.band
  have := g.big
  have := g.thick
  exact ⟨by have := lane.corridor.step lane.text (i:=origin) (j:=x)
              (by omega) pos (by omega)
            rwa [lane.atSite] at this,
    lane.corridor.observed_at lane.text (by omega) (by omega)⟩

theorem inside (yes : F.Yes R w n) (near : F.lo≤origin+100*s.R) (extend : origin<F.hi) :
    F.hi<F.lo+1004*g.base*F.q ∧ F.hi<origin+g.G := by
  have := lane.band
  have := lane.size_bound
  have := g.thick
  have len' := lane.corridor.natural yes (by omega) (by omega)
  have := Nat.mul_le_mul_left (1004*g.base) yes.small
  have := g.room
  simp only [Nat.mul_assoc] at *
  exact ⟨len',by omega⟩

theorem trace_clip (run : CleanRun T R A.text (i+width) target pitch f)
    (late : i+width≤target) (near : width≤100*s.R) :
    ∃ F : Run α, F.Yes R w 0 ∧ F.lo≤origin+width ∧
      origin+min g.G (target-i)≤F.hi ∧ F.q=pitch ∧ F.f=shift f ((i:Int)-origin) := by
  have := lane.size_bound
  have := lane.band
  have := lane.corridor.1
  obtain ⟨F,l,r,per,phase,sup⟩ := Run.maximal (R:=R) (w:=w) (a:=origin+width)
    (b:=origin+min g.G (target-i)) (by omega) (by omega) run.small
    (shifted_least run.least ((i:Int)-origin)) (by
      intro z left right
      obtain ⟨eq,lt⟩ := lane.raw_at (x:=z.toNat) (by omega) (by omega)
      have e := run.read (K.coord w z.toNat) (by omega) (by omega)
      have h := (Prod.mk.inj (lt.symm.trans e)).1
      rw [Int.toNat_of_nonneg (by omega), show (K.coord w z.toNat:Int)=i-origin+z by omega] at h
      exact h)
  exact ⟨F,⟨sup,by omega⟩,l,r,per,phase⟩

end InLane
end
end GSH.Mixed.Geom
