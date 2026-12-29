module

public import GSH.Mixed.Geom.HeldPrefix

@[expose] public section

/-! Obtain a simultaneous live site beyond an arbitrary specified cost.
The site is proved using the extended chart, so that the proof also
handles a final hard operation with an early stopping time. -/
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


def Inward (W : Almanac T R s C L D) (t u : Tape α M D g.d) (source cost : Nat) :=
  ∃ j, SamePast t u j ∧ source<j ∧ j<W.stop t ∧ j<W.stop u ∧
    (W.line t).site j ∧ (W.line u).site j ∧
    (W.line t).clock s.δ source+cost*s.δ<(W.line t).clock s.δ j

def inwardSpace (s : GSH.Sites.Scale) (g : RawScale) (C : Code α M) (cost : Nat) :=
  stripLength s g C (4000*g.base) cost+stripWidth s g C (4000*g.base)≤Trial.reach g

theorem PowerBound.site (z : PowerBound R A.text a b)
    (start : a≤i) (endAt : i+stripWidth s g C (4000*g.base)≤b) (live : b≤A.stop) :
    ∃ j, A.line.site j ∧ i+8*s.δ≤j ∧ j<b := by
  have p := (z.noPower A.space.align T).sub start endAt
  obtain ⟨j,site,lo,hi⟩ := GSH.Sites.Minima.site C (canonical _ _)
    (L:=stripWidth s g C (4000*g.base)) ⟨Nat.le_refl _⟩ p
    (T:=A.chart) (Nat.le_trans endAt live) A.within (fun _ => Iff.rfl)
  exact ⟨j,site,lo,by omega⟩

theorem PowerBound.paid (z : PowerBound R A.text a b)
    (endAt : j≤b) (through : j≤A.stop)
    (span : a+stripLength s g C (4000*g.base) cost≤j) :
    A.cost a+cost*s.δ<A.cost j := by
  have p := (z.noPower A.space.align T).sub (Nat.le_refl _) endAt
  apply GSH.Sites.Minima.strip C (canonical _ _) (L:=stripWidth s g C (4000*g.base))
    ⟨Nat.le_refl _⟩ p (R:=A.chart) through A.within (fun _ => Iff.rfl) A.ends
  exact span

theorem Protected.inward (h : Protected R t u a (Trial.reach g))
    (hard : W.Final) (room : inwardSpace s g C cost)
    (wf : WellFormed L t) (wf' : WellFormed L u) (before : source≤a) :
    Inward W t u source cost := by
  let d := a+stripLength s g C (4000*g.base) cost
  have bound : d+stripWidth s g C (4000*g.base)≤a+Trial.reach g := by
    unfold inwardSpace at room
    unfold d
    omega
  let B := W.extended t wf
  have live : a+Trial.reach g≤headAt t := h.past.lengths.1
  have stop : B.stop=headAt t+1 := rfl
  have z : PowerBound R B.text a (a+Trial.reach g) := h.power
  obtain ⟨j,site,lo,hi⟩ := PowerBound.site (A:=B) z (i:=d) (Nat.le_add_right ..)
    bound (by omega)
  have past := h.past.shorter (show j≤a+Trial.reach g by omega)
  have original : (W.line t).site j := site
  have also := W.same_site wf wf' past original
  have here : j<W.stop t := hard.available wf past.lengths.1 original
  have there : j<W.stop u := hard.available wf' past.lengths.2 also
  have through : j≤(W.actual t wf).stop := Nat.le_of_lt here
  have paid : (W.line t).clock s.δ a+cost*s.δ<(W.line t).clock s.δ j :=
    PowerBound.paid (A:=W.actual t wf) h.power (Nat.le_of_lt hi) through
      (show d≤j by omega)
  have later : source<j := by
    have := W.space.facts
    have := W.space.large
    unfold d at lo
    omega
  exact ⟨j,past,later,here,there,original,also,Nat.lt_of_le_of_lt
    (Nat.add_le_add_right ((W.line t).ordered s.δ before) _) paid⟩

theorem Protected.sealed (h : Protected R t u a (Trial.reach g))
    (hard : W.Final) (room : inwardSpace s g C cost)
    (wf : WellFormed L (cutSeal t).1) (wf' : WellFormed L (cutSeal u).1)
    (before : source≤a) :
    ((cutSeal t).1=(cutSeal u).1 ∧ Through (cutSeal t).1) ∨
    Inward W (cutSeal t).1 (cutSeal u).1 source cost :=
  h.segment.imp_right (fun v => v.inward hard room wf wf' before)

end
end GSH.Mixed.Geom

