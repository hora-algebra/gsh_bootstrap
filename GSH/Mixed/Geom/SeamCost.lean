module

public import GSH.Mixed.Geom.SeamStep

@[expose] public section

/-! A long straight strip reaches a site of the true chart
even if a final hard clips the chart stop. -/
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


theorem Straight.final (fixed : Straight K w a b) (text : t=K.project w T y)
    (bare : Bare R w a b k) (hard : W.Final) (ok : WellFormed L t)
    (start : K.coord w a≤x) (room : x+stripWidth s g C k≤K.coord w b) :
    x<W.stop t := by
  have clear := (fixed.noPower text bare W.space.align).sub start room
  have bounded := (K.coord_mono w fixed.live).1
  rw [Control.coord_last text] at bounded
  let V₀ := W.extended t ok
  have stop : V₀.stop=headAt t+1 := rfl
  obtain ⟨u,first,lo,hi⟩ :=
    GSH.Sites.Minima.site C (canonical _ _) (L:=stripWidth s g C k)
      ⟨Nat.le_refl _⟩ clear (T:=V₀.chart)
        (show x+stripWidth s g C k≤V₀.stop by omega) V₀.within (fun _ => Iff.rfl)
  have live : u<W.stop t := hard.available ok (by omega) first
  omega

def seamCost (s : GSH.Sites.Scale) (g : RawScale) (C : Code α M) :=
  stripLength s g C (4000*g.base) 101

def seamSpace (s : GSH.Sites.Scale) (g : RawScale) (C : Code α M) : Prop :=
  seamCost s g C + stripWidth s g C (4000*g.base)≤Trial.reach g

variable {ok : WellFormed L t}

namespace HighOrigin
variable (h : HighOrigin P w y (W.actual t ok) n a b (b+Trial.reach g) i)
    (hard : W.Final) (room : seamSpace s g C) (east : Trial.EastBand P w b)
include h hard room east

theorem paid :
    let j := K.coord w b+seamCost s g C
    j<W.stop t ∧ (W.line t).clock s.δ i+101*s.δ < (W.line t).clock s.δ j := by
  let j := K.coord w b+seamCost s g C
  have guard := h.high.straight
  have bare := east.guard.inside (Nat.le_refl _) (show b+Trial.reach g≤b+g.G by
    unfold Trial.reach;omega)
  have := guard.fix _ (Nat.le_add_right b (Trial.reach g)) (Nat.le_refl _)
  unfold seamSpace at room
  have text : t=K.project w T y := h.text
  have endAt : j<W.stop t := guard.final text bare hard ok (by unfold j;omega)
    (by unfold j;omega)
  have active : j≤(W.actual t ok).stop := Nat.le_of_lt endAt
  have p : (W.line t).clock s.δ (K.coord w b)+101*s.δ < (W.line t).clock s.δ j :=
    guard.paid (A:=W.actual t ok) h.text bare (Nat.le_refl _)
      (by unfold j;omega) active (Nat.le_refl _)
  exact ⟨endAt,Nat.lt_of_le_of_lt (Nat.add_le_add_right ((W.line t).ordered s.δ h.endAt) _) p⟩

theorem timely : (W.line t).next i<K.coord w b+seamCost s g C ∧ (W.line t).next i<W.stop t := by
  obtain ⟨endAt,paid⟩ := h.paid hard room east
  have early : (W.line t).next i<K.coord w b+seamCost s g C := by
    apply Nat.lt_of_not_ge
    intro late
    have beyond := (W.line t).ordered s.δ late
    have high : (W.line t).clock s.δ ((W.line t).next i)≤(W.line t).clock s.δ i+100*s.δ :=
      (W.actual t ok).metric.cost_high h.live
    omega
  exact ⟨early,Nat.lt_trans early endAt⟩

theorem arrival (short : θ≤s.g) :
    (W.actual t ok).Arrival i (K.coord w b) θ ((W.line t).next i) :=
  h.landing short (h.timely hard room east).2

end HighOrigin
end
end GSH.Mixed.Geom
