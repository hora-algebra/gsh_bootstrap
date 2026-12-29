module

public import GSH.Mixed.Geom.LowOrbit

@[expose] public section

/-!
Reconstruct a default step without the old visit coordinate.
Only the first threshold, or any threshold selecting the same
first site, is needed. A still hidden compulsory bit at this
first site must be supplied on a genuine agreement.
-/
set_option autoImplicit false
namespace GSH.Recall.Line
open scoped Classical
noncomputable section
variable {P Q : Line} {x y p t a δ g : Nat}

def land (P : Line) (x : Nat) :=
  min (P.pick (x+P.delay)) (first P.post P.bound x)

def receiveAt (P : Line) (t : Nat) := P.land (P.pick t)

theorem force_probe (h : P.Measured δ g) (old : P.site p) (live : p<P.bound) :
    P.force p = first P.post P.bound (P.probe p) := by
  have f : IsFirst P.post P.bound (p+1) (P.force p) := search _ _ _
  have s : IsFirst P.site P.bound (P.theta p) (P.probe p) := search _ _ _
  have := f.lower
  have := s.lower
  have := P.ahead p
  apply Nat.le_antisymm
  · exact search_mono _ _ (by omega)
  · by_cases yes : P.force p < P.bound
    · have := h.huge p (P.force p) (by omega) yes old (f.yes yes)
      have := h.front p
      have probe := s.least _ (by omega) yes (P.marked _ yes (f.yes yes))
      exact (search _ _ _).least _ probe yes (f.yes yes)
    · have := (search P.post P.bound (P.probe p)).upper
      omega

theorem receive_next (h : P.Measured δ g) (old : P.site p) (live : p<P.bound)
    (threshold : P.pick t=P.probe p) : P.receiveAt t=P.next p := by
  rw [receiveAt,threshold,land,next,ite_eq_left live,force_probe h old live]
  rfl

theorem receive_suffix (le : a≤P.bound) (t : Nat) :
    P.receiveAt (a+t)=a+(P.suffix a).receiveAt t := by
  rw [receiveAt,land,pick_suffix le,Nat.add_assoc,pick_suffix le,first_suffix _ le]
  change min (a+_) (a+first (P.suffix a).post (P.suffix a).bound _) =
    a+min ((P.suffix a).pick (_+(P.suffix a).delay)) _
  rw [show (P.suffix a).delay=P.delay from rfl]
  omega

namespace Right
variable (h : P.Right Q t)
include h

theorem first_post (known : P.pick t < P.bound → P.post (P.pick t)=Q.post (P.pick t)) :
    first P.post P.bound (P.pick t)=first Q.post Q.bound (Q.pick t) := by
  rw [←h.after (Nat.le_refl t),←h.stop]
  apply search_change
  intro i late live
  apply Classical.byContradiction
  intro diff
  have same := h.hidden i late live diff
  subst i
  exact diff (known live)

theorem receive (known : P.pick t < P.bound → P.post (P.pick t)=Q.post (P.pick t)) :
    P.receiveAt t=Q.receiveAt t := by
  have land : P.pick (P.pick t+P.delay)=Q.pick (Q.pick t+Q.delay) := by
    rw [←h.after (Nat.le_refl t),←h.delay]
    by_cases live : P.pick t<P.bound
    · have lower : min t P.bound ≤ P.pick t := (search _ _ _).lower
      exact h.after (by omega)
    · have a : IsFirst P.site P.bound (P.pick t+P.delay) (P.pick (P.pick t+P.delay)) :=
        search _ _ _
      have b : IsFirst Q.site Q.bound (P.pick t+P.delay) (Q.pick (P.pick t+P.delay)) :=
        search _ _ _
      have := a.lower
      have := a.upper
      have := b.lower
      have := b.upper
      have := h.stop
      omega
  unfold receiveAt Line.land
  rw [land,h.first_post known]

end Right
end
end GSH.Recall.Line
