module

public import GSH.Mixed.Geom.Inward

@[expose] public section

/-! Extending the tile calculation through a prescribed literal
distance on any common epoch with an inward guard. -/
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

open GSH.Mix.Runs GSH.Recall GSH.Mixed.Cold
variable {u v u' v' : Tape α M D g.d} {h cost center source : Nat}
  {W : Almanac T R s C L D}


def viewedSpace (s : GSH.Sites.Scale) (g : RawScale) (C : Code α M) (bound : Nat) :=
  bound+s.δ+500*s.R+stripWidth s g C (4000*g.base)+20*g.d≤Trial.reach g

theorem Protected.grid (h : Protected R t u center (Trial.reach g))
    (wf : WellFormed L t) (wf' : WellFormed L u)
    {bound : Nat} (room : viewedSpace s g C bound) (early : i≤center+bound) :
    W.grid t i=W.grid u i := by
  let B := W.extended t wf
  let d := center+bound+s.δ+299*s.R
  have full : center+Trial.reach g≤B.stop := by
    have := h.past.lengths.1
    change center+Trial.reach g≤headAt t+1
    unfold headAt
    omega
  have z : PowerBound R B.text center (center+Trial.reach g) := h.power
  obtain ⟨j,site,lo,hi⟩ := PowerBound.site (A:=B) z (i:=d)
    (by unfold d;omega) (by unfold d;unfold viewedSpace at room;omega) full
  exact Timeline.settled_grid (A:=B) (B:=W.extended u wf') (P:=W.P)
    (o:=W.o t) (o':=W.o u) (p:=center+bound) (h.past.shorter (Nat.le_of_lt hi))
    (Nat.lt_of_lt_of_le hi full) rfl rfl site (by change d≤j;omega) (by omega)

theorem Inward.next (h : Inward W t u source (cost+100))
    (wf : WellFormed L t) (live : source<W.stop t) :
    Inward W t u ((W.line t).next source) cost := by
  obtain ⟨j,past,_,here,there,site,other,high⟩ := h
  have cheap : (W.line t).clock s.δ ((W.line t).next source)≤
      (W.line t).clock s.δ source+100*s.δ := (W.actual t wf).metric.cost_high live
  rw [Nat.add_mul] at high
  have late : (W.line t).next source<j := by
    apply Nat.lt_of_not_ge
    intro bad
    have := (W.line t).ordered s.δ bad
    omega
  exact ⟨j,past,late,here,there,site,other,by omega⟩

end
end GSH.Mixed.Geom
