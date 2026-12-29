module

public import GSH.Mixed.Geom.InLane

@[expose] public section

/-! A concrete raw flight records just the arm-specific
conditions not already supplied by the pilot sweep. -/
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


theorem _root_.GSH.Mixed.Trial.Band.in_place {H : Trial.Cut α} (yes : Trial.Band P H) :
    Trial.WestBand P H.word H.b ∧ Trial.EastBand P H.word H.b ∧
    HighMeeting K H.word (H.b-Trial.reach g) H.b H.b (H.b+Trial.reach g) := by
  have e : Trial.East R H (H.word.drop H.b) := Or.inl H.keep
  have first := yes.west (H.word.drop H.b)
  have next := yes.east e
  have meet := yes.self e
  rw [H.keep] at first next meet
  exact ⟨first,next,meet⟩

structure Flight (P : Pins K) (w : Word α) (s : GSH.Sites.Scale) (q c : Nat) : Prop where
  margin : q+seamMargin K≤c
  path : c≤q+100*s.R ∨
    ∃ F, Shifted P w c F ∧ F.lo+2*K.pre+2*g.d≤c ∧ F.lo≤q+100*s.R
  ahead : NextShape P w c
  quiet : SignedRight K w c

namespace InLane
variable {beginAt origin : Nat} (lane : InLane A K w y beginAt origin i)
include lane

theorem sweep (span : x≤100*s.R) :
    ∃ j, RawSweep K w s j origin x ∧ j+20*s.g+30*g.d≤origin ∧
      origin+x+2*g.d≤j+2*K.pre := by
  obtain ⟨j,k,l,r⟩ := lane.raw_key
  have := A.space.large
  have := A.space.facts
  have := A.space.room
  have := lane.width
  exact ⟨j,⟨A.space.align,k,by omega,by omega⟩,by omega,by omega⟩

variable (flight : Flight P w s origin c)
include flight

theorem placed : Raw.High g beginAt origin c := by
  have := flight.margin
  have := lane.size_bound
  have := Nat.le_mul_of_pos_right (4*g.base) g.positive
  have := Nat.le_mul_of_pos_right g.base g.positive
  have := K.scales
  refine ⟨lane.band,?_,by omega⟩
  rcases flight.path with short|⟨F,shifted,_,near⟩
  · omega
  have := shifted.support.offset
  have := shifted.support.small
  have := Nat.mul_le_mul_left (2*g.base) shifted.support.small
  have e := shifted.early
  unfold Run.pos at e
  simp only [Nat.mul_assoc] at *
  omega

theorem position : K.coord w c+origin=i+c := by
  have := (lane.placed flight).fits
  change beginAt+8*g.G≤c ∧ c=c ∧ c≤beginAt+12*g.G at this
  have := lane.band
  have := flight.margin
  have eq := lane.corridor.step lane.text (i:=origin) (j:=c) (by omega) (by omega) (by omega)
  rwa [lane.atSite] at eq

theorem lit (clean : P.lamp.clean (line R.letter w) c) : LitLeft P w c := by
  refine ⟨clean,?_⟩
  rcases flight.path with short|⟨F,h,seen,_⟩
  · obtain ⟨j,z,l,r⟩ := lane.sweep (x:=100*s.R) (Nat.le_refl _)
    have := flight.margin
    exact .inl ⟨s,j,z.align,z.key,by omega,by omega⟩
  exact .inr ⟨F,h,seen⟩

theorem banded {j₀ : Int} (nonneg : 0≤j₀)
    (test : P.lamp.tests g.d j₀ (line R.letter (letters A.text)) (K.coord w c)) :
    Trial.Band P (Trial.high lane.offer (lane.placed flight)) := by
  have := (lane.placed flight).fits
  change beginAt+8*g.G≤c ∧ c=c ∧ c≤beginAt+12*g.G at this
  have := lane.size_bound
  have := g.thick
  have v := lane.corridor.tests lane.text (P:=P) (c:=c) (by omega) (by omega) nonneg test
  exact Trial.high_band lane.offer (lane.placed flight) (lane.lit flight v.1)
    ⟨flight.ahead,v.2.1,v.2.2⟩ flight.quiet

end InLane
end
end GSH.Mixed.Geom
