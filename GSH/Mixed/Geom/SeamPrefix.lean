module

public import GSH.Mixed.Geom.SeamCost
public import GSH.Mixed.Geom.SmoothLive
public import GSH.Incidence.Literal
public import GSH.Mixed.Geom.SmoothTrans

@[expose] public section

/-! All uses of a fixed physical west share the raw seam
coordinate and literal entry letters. Their structural prefixes
are smooth through the protected source. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}
open GSH.Recall
variable {W : Cold.Almanac T R s C L D}
  {w' : Word α} {y' : Run α → Prior → D} {A' : Timeline T R s C L D}
  {k d e p₀ origin beginAt : Nat}


namespace Departure
variable (west : Departure P w t T n a c) (moved : Departure P w' u T n a d)
    (old : t=K.project w T y) (new : u=K.project w' T y')
    (part : Fragment R w w' 0 a) (data : WestData K w a y y')
    (guard : n+2*g.base*g.d≤a)
include west moved old new part data guard

theorem preserved :
    c=d ∧ (∀ x, x+seamMargin K≤c → Smooth R.letter t u x) ∧
      ∀ z : Int, 0≤z → z<c → line R.letter (Tape.letters t) z=line R.letter (Tape.letters u) z := by
  have := Nat.le_mul_of_pos_right (2*g.base) g.positive
  have eq := (west.shape.sight part.left west.guard (by omega)).read part data T
  have match₀ := west.balance.length T y
  have match₁ := moved.balance.length T y'
  rw [eq] at match₀
  have gap : c=d := match₀.symm.trans match₁
  refine ⟨gap,?_,?_⟩
  · intro x early
    have l := west.smooth old guard early
    rw [eq] at l
    exact Tape.Smooth.trans l (moved.smooth new guard (by omega)).symm
  intro z lo hi
  have l := west.words old guard (by omega) z hi
  rw [eq] at l
  exact l.trans (moved.words new guard (by omega) z (by omega)).symm

theorem westCut (source : Nat) :
    cut (fromGap R.letter t source) 0 ((c:Int)-source)=
      cut (fromGap R.letter u source) 0 ((d:Int)-source) := by
  obtain ⟨eq,_,same⟩ := west.preserved moved old new part data guard
  rw [←eq]
  apply cut_same
  intro z lo hi
  exact same _ (by omega) (by omega)

end Departure

namespace InLane
variable (lane : InLane A K w y beginAt origin i) (flight : Flight P w s origin a)
include lane flight

theorem clear : Unmarked A.observed i (K.coord w a+1) := by
  have := lane.bounds
  have := lane.size_bound
  have := lane.ruler
  have := lane.position flight
  have := lane.band
  have bound := (lane.placed flight).fits
  change beginAt+8*g.G≤a ∧ a=a ∧ a≤beginAt+12*g.G at bound
  intro j lo hi
  exact lane.corridor.silent lane.text (by omega) (by omega)

theorem distance (same : K.coord w a=d) :
    a-Trial.reach g + 2*g.base*g.d≤a ∧ d+(a-Trial.reach g)<i+a ∧
      i+seamMargin K≤d := by
  rw [←same]
  exact lane.guard flight

theorem previous (part : Fragment R w w' 0 a)
    (same : K.coord w a=d) :
    d≤i+100*s.R ∨
      ∃ F, Shifted P w' a F ∧ F.lo+d≤i+a+100*s.R := by
  have := lane.position flight
  rcases flight.path with short|⟨F,motion,seen,near⟩
  · left;omega
  obtain ⟨G,pair,shifted⟩ := part.shifted motion seen
  exact Or.inr ⟨_,shifted,by rw [pair.start];omega⟩

end InLane
end
end GSH.Mixed.Geom
