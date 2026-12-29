module

public import GSH.Mixed.Geom.RawFlights

@[expose] public section

/-! A live departure in the central part of an offered high
region. Its raw key precedes the site and is preserved exactly
under projection. -/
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


structure InLane (A : Timeline T R s C L D) (K : Control R)
    (w : Word α) (y : Run α → Prior → D) (p q i : Nat) : Prop where
  offer : (R.layout w).Offers (.high p)
  text : A.text=K.project w T y
  band : p+9*g.G≤q ∧ q≤p+11*g.G
  atSite : K.coord w q=i
  site : A.line.site i
  live : i<A.stop
  size : L≤80*g.base
  small : seamMargin K≤s.R
  width : s.δ≤K.pre

namespace InLane
variable {beginAt origin : Nat} (lane : InLane A K w y beginAt origin i)
include lane

theorem corridor : Corridor R w beginAt (beginAt+20*g.G) := high_corridor lane.offer

theorem size_bound : 1000*s.δ≤80*g.base ∧
    1000*s.R≤s.δ ∧ 100*g.d<s.R ∧ g.d<s.δ ∧
    4*g.base*g.d≤g.G ∧ 10000*g.base≤g.G := by
  have := A.space.large
  have := A.space.long
  have := A.space.facts
  have := lane.size
  have := g.room
  have := Nat.le_mul_of_pos_right (10000*g.base) g.positive
  rw [Nat.mul_assoc] at *
  omega

theorem ruler : K.coord w beginAt+origin=i+beginAt ∧
    K.coord w (beginAt+20*g.G)+beginAt=K.coord w beginAt+(beginAt+20*g.G) := by
  have := lane.band
  have e := (lane.corridor.straight lane.text).fix origin (by omega) (by omega)
  rw [lane.atSite] at e
  exact ⟨e.symm,(lane.corridor.straight lane.text).fix _ (by omega) (Nat.le_refl _)⟩

theorem bounds : K.coord w beginAt+9*g.G≤i ∧
    i+9*g.G≤K.coord w (beginAt+20*g.G) ∧ i+9*g.G≤headAt A.text := by
  have := lane.band
  have := lane.ruler
  have m := (K.coord_mono w lane.offer.1).1
  rw [Control.coord_last lane.text] at m
  omega

theorem raw (lo : K.coord w beginAt≤j) (hi : j≤K.coord w (beginAt+20*g.G)) :
    ∃ v, beginAt≤v ∧ v≤beginAt+20*g.G ∧ K.coord w v=j ∧ v+i=origin+j := by
  have := lane.ruler
  let v := beginAt+(j-K.coord w beginAt)
  have v₀ : beginAt≤v ∧ v≤beginAt+20*g.G ∧ v+i=origin+j := by unfold v;omega
  have := (lane.corridor.straight lane.text).fix v v₀.1 v₀.2.1
  exact ⟨v,v₀.1,v₀.2.1,by omega,v₀.2.2⟩

theorem raw_key :
    ∃ v, rawKey R w s v ∧ v+s.δ≤origin+5*s.R ∧ origin≤v+s.δ+5*s.R := by
  obtain ⟨z,lit,lt,gt,_⟩ := A.key lane.site lane.live
  have := lane.bounds
  have := lane.size_bound
  have room := A.space.room
  obtain ⟨v,lo,hi,eq,offset⟩ := lane.raw (j:=z) (by omega) (by omega)
  have := lane.band
  refine ⟨v,lane.corridor.key lane.text lo (by omega) ?_,by omega,by omega⟩
  rw [eq]
  rintro ⟨q,p,h,repeat'⟩
  apply lit
  refine ⟨q,p,h,?_⟩
  intro j l r
  have open₁ := lane.corridor.silent lane.text (i:=j) (by omega) (by omega)
  have open₂ := lane.corridor.silent lane.text (i:=j+q) (by omega) (by omega)
  apply Prod.ext
  · exact (signal_label T R.letter A.text (j+q)).trans
      ((repeat' _ l r).trans (signal_label T R.letter A.text j).symm)
  exact open₂.trans open₁.symm

end InLane
end
end GSH.Mixed.Geom
