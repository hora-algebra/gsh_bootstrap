module

public import GSH.Mixed.Geom.CostStrip

@[expose] public section

/-! All visits in a checkpoint search near the center of the
raw window, and all their possible senders, have genuine raw
sites. Only the geometric ingress and egress costs are used. -/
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

open GSH.Mix.Runs
open GSH.Recall
variable {cost : Nat}


variable {sizeH n₀ : Nat}
def searchCost (sizeH n : Nat) := 1000+110*sizeH+100*n

theorem search_mid
    (view : (R.layout w).Offers (.high beginAt))
    (text : A.text=K.project w T y)
    (room : stripLength s g C (4000*g.base) (searchCost sizeH n₀)≤g.G)
    (path : Path A.line)
    (within : K.coord w beginAt+11*g.G≤A.stop)
    (early : path.cost s.δ 0≤A.cost (K.coord w beginAt+9*g.G)+100*s.δ)
    (late : A.cost (K.coord w beginAt+11*g.G)≤path.cost s.δ path.last+100*s.δ) :
    ∃ j, j+n₀≤path.last ∧
      path.cost s.δ 0+110*(sizeH*s.δ)≤path.cost s.δ j ∧
      ∀ q, j≤q → q≤j+n₀ →
        K.coord w beginAt+10*g.G<path.time q ∧ path.time q<K.coord w beginAt+11*g.G ∧
        ∀ i, i<q → path.InBand s.δ sizeH i q →
          K.coord w beginAt+9*g.G<path.time i ∧ path.time i<K.coord w beginAt+11*g.G := by
  have limits : ∀ k, k≤10 → A.cost (K.coord w beginAt+k*g.G)+
      searchCost sizeH n₀*s.δ < A.cost (K.coord w beginAt+k*g.G+g.G) := by
    intro k bound
    have := Nat.mul_le_mul_right g.G bound
    exact guard_cost view text room (by omega) (by omega) (by omega)
  have lower := limits 9 (by decide)
  have upper := limits 10 (by decide)
  rw [show K.coord w beginAt+9*g.G+g.G=K.coord w beginAt+10*g.G by omega,
    searchCost,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at lower
  rw [show K.coord w beginAt+10*g.G+g.G=K.coord w beginAt+11*g.G by omega,
    searchCost,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at upper
  have step : (300+100*n₀)*s.δ = 300*s.δ+100*(n₀*s.δ) := by
    rw [Nat.add_mul,Nat.mul_assoc]
  obtain ⟨j,through,mid⟩ := path.many A.metric (n:=n₀)
    (a:=K.coord w beginAt+10*g.G) (b:=K.coord w beginAt+11*g.G)
    (by change A.cost _ + _ < A.cost _;omega)
    (by change _≤A.cost _ + _;omega) late
  have base : A.cost (K.coord w beginAt+10*g.G)≤path.cost s.δ j :=
    A.cost_mono (Nat.le_of_lt (mid j (by omega) (by omega)).1)
  refine ⟨j,through,by omega,?_⟩
  intro q start stop
  have visible := mid q start stop
  refine ⟨visible.1,visible.2,?_⟩
  intro i earlier inside
  have := path.monotone s.δ start (by omega)
  have := inside.2
  have := path.order (Nat.le_of_lt earlier) (by omega)
  refine ⟨?_,by omega⟩
  apply Nat.lt_of_not_ge
  intro bad
  have small : path.cost s.δ i≤A.cost (K.coord w beginAt+9*g.G) := A.cost_mono bad
  omega

end
end GSH.Mixed.Geom
