module

public import GSH.Mixed.Geom.Flight

@[expose] public section

/-! All high-origin hypotheses from actual, bounded raw
placement data. The margin assumptions are independent of
the requested color and pilot address. -/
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


namespace InLane
variable {beginAt origin : Nat} (lane : InLane A K w y beginAt origin i)
    (flight : Flight P w s origin c)
include lane flight

theorem guard :
    c-Trial.reach g+2*g.base*g.d≤c ∧
    K.coord w c+(c-Trial.reach g)<i+c ∧ i+seamMargin K≤K.coord w c := by
  have := lane.position flight
  have := flight.margin
  have := (lane.placed flight).shift
  have bounds := (lane.placed flight).fits
  change beginAt+8*g.G≤c ∧ c=c ∧ c≤beginAt+12*g.G at bounds
  have := Trial.room K
  have := g.gap
  have := g.positive
  simp only [Nat.mul_assoc] at *
  unfold Trial.reach at *
  omega

theorem originAt {j₀ : Int} (nonneg : 0≤j₀)
    (test : P.lamp.tests g.d j₀ (line R.letter (letters A.text)) (K.coord w c)) :
    HighOrigin P w y A (c-Trial.reach g) c c (c+Trial.reach g) i := by
  obtain ⟨a,b,high⟩ := (lane.banded flight nonneg test).in_place
  have := lane.guard flight
  have := lane.position flight
  have := K.scales
  have := Nat.le_mul_of_pos_right (2*g.base) g.positive
  refine ⟨high,a.left.shape,b.right,b.quiet,by omega,lane.small,lane.size,lane.text,
    lane.site,lane.live,by omega,by omega,?_⟩
  rcases flight.path with low|⟨F,shifted,_,near⟩
  · exact .inl (by omega)
  exact .inr ⟨F,shifted,by omega⟩

theorem micro (test : P.lamp.tests g.d 0 (line R.letter (letters A.text)) (K.coord w c))
    (τ : Int) (next : GSH.Mix.Microscopic.Next (P.lamp.right (line R.letter (letters A.text)))
      (K.coord w c) τ) :
    Unmarked (observed T R A.text) (K.coord w c+20*s.R) (τ+P.lamp.k).toNat := by
  have high := lane.originAt flight (Int.le_refl _) test
  have east := (lane.banded flight (Int.le_refl _) test).in_place.2.1
  have light := high.high.light high.before east lane.text
  have := P.period
  have := K.small
  have := A.space.facts
  exact light.light.clear east.bank.cover lane.text (by omega) (by omega) next

end InLane
end
end GSH.Mixed.Geom
