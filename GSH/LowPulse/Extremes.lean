module

public import GSH.LowPulse.Block

@[expose] public section

/-!
Unilateral verification of extrema. The left test checks
extremality only on a positive assertion. On the right,
test whether any allowed left vector gives the asserted
total. One selected left entry suffices for each negative.
-/
set_option autoImplicit false
namespace GSH.LowPulse
open Pack
variable {I : Type}

abbrev Extreme := Bool → Bool
abbrev Summand (I : Type) := Vec I → Prop

noncomputable section
open Classical
namespace Block
variable (b : Block I) {x y z : Vec I} {L : Summand I} {e : Extreme}

def edges (z : Vec I) : Extreme := fun t => decide (z=b.side t)

def sideL (L : Summand I) (e : Extreme) (x : Vec I) :=
  ∀ t, e t=true → ∀ x', L x' → ∀ j, if t then x' j≤x j else x j≤x' j

def sideR (b : Block I) (L : Summand I) (e : Extreme) (y : Vec I) :=
  ∀ t, e t=true ↔ ∃ x, L x ∧ valSum x y=b.side t

def pin (b : Block I) (z : Vec I) (t : Bool) :=
  if h : ∃ j, z j≠b.side t j then some h.choose else none

def stable (b : Block I) (L : Summand I) (x z : Vec I) :=
  ∀ t j, b.pin z t=some j → ∀ x', L x' → x' j=x j

theorem edgesL (h : ∀ x', L x' → b.ok (valSum x' y)) :
    sideL L (b.edges (valSum x y)) x := by
  intro t d x' l j
  have e : valSum x y=b.side t := of_decide_eq_true d
  have m := h x' l j
  have u := congrFun e j
  unfold side at u
  simp only [valSum,Digit] at u m
  cases t <;> simp at * <;> omega

theorem edgesR (l : L x) (f : b.stable L x (valSum x y)) :
    b.sideR L (b.edges (valSum x y)) y := by
  intro t
  constructor
  · intro d;exact ⟨x,l,of_decide_eq_true d⟩
  · rintro ⟨x',l',e⟩
    apply decide_eq_true
    funext j
    by_cases h : ∃ i, valSum x y i≠b.side t i
    · have u : b.pin (valSum x y) t=some h.choose := by simp only [pin,dite_eq_left h]
      have k := congrFun e h.choose
      unfold valSum at k
      erw [f t h.choose u x' l'] at k
      exact False.elim (h.choose_spec k)
    · exact Classical.byContradiction fun d => h ⟨j,d⟩

theorem verified (h : ∀ x', L x' → b.ok (valSum x' y))
    (l : L x) (a : sideL L e x) (r : b.sideR L e y) :
    b.edges (valSum x y)=e := by
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [r]
  constructor
  · intro d;exact ⟨x,l,of_decide_eq_true d⟩
  · rintro w
    have u := a t ((r t).mpr w)
    obtain ⟨x',l',d⟩ := w
    apply decide_eq_true
    funext j
    have g := u x' l' j
    have m := h x l j
    have k := congrFun d j
    simp only [side,valSum,Digit] at k m ⊢
    cases t <;> simp at * <;> omega

end Block
end
end GSH.LowPulse

