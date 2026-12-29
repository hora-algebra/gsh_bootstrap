module

public import GSH.Orbit.Demand

@[expose] public section

/-!
The unmarked case. If one point in the interior sees external
references, every point with the indicated margins sees those
same references. No absolute spacing bound on the extension is
assumed.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

open Mix.Residues
variable {L : Lamp A} {a : Factors L} {u : Demand a}


structure Readings (L : Lamp A) (f : Line A) (x z t : Int) : Prop where
  west : Last (L.left f) x z
  east : Next (L.right f) x t

def Lamp.definedAt (L : Lamp A) (f : Line A) (x : Int) :=
  ∃ z t, Readings L f x z t

def Demand.Passes (u : Demand a) (d threshold : Int) (f : Line A) (c : Int) :=
  ∃ z t, Readings L f c z t ∧ u.meets c z t ∧ L.tests d threshold f c

theorem Readings.unique {z' t' : Int}
    (h : Readings L f x z t) (g : Readings L f x z' t') :
    z=z' ∧ t=t' :=
  ⟨Int.le_antisymm (g.west.2.2 _ h.west.1 h.west.2.1)
    (h.west.2.2 _ g.west.1 g.west.2.1),Aligned.next_unique h.east g.east⟩

theorem Readings.atPoint (e : Readings L f x z t) (lo : z≤y) (hi : y≤t)
    (left : ∀ w, l≤w → w≤r → ¬L.left f w)
    (right : ∀ w, l≤w → w≤r → ¬L.right f w)
    (lx : l≤x) (ux : x≤r) (ly : l≤y) (uy : y≤r) :
    Readings L f y z t := by
  refine ⟨⟨e.west.1,lo,?_⟩,⟨e.east.1,hi,?_⟩⟩
  · intro w h b
    exact e.west.2.2 w h (Classical.byContradiction
      (fun c => left w (by omega) (by omega) h))
  intro w h b
  exact e.east.2.2 w h (Classical.byContradiction
      (fun c => right w (by omega) (by omega) h))

structure Quiet (L : Lamp A) (f : Line A) (l r : Int) : Prop where
  left : ∀ w, l≤w → w≤r → ¬L.left f w
  right : ∀ w, l≤w → w≤r → ¬L.right f w

theorem Quiet.same (s : Quiet L f l r) (e : Readings L f x z t)
    (lx : l≤x) (ux : x≤r) (ly : l≤y) (uy : y≤r) :
    Readings L f y z t := by
  have a := e.west.2.1
  have b := e.east.2.1
  apply e.atPoint _ _ s.left s.right lx ux ly uy
  · exact Classical.byContradiction (fun n => s.left z (by omega) (by omega) e.west.1)
  exact Classical.byContradiction (fun n => s.right t (by omega) (by omega) e.east.1)

theorem blank (p : Least q g) (none : q<L.B)
    (same : Same l r f g) :
    Quiet L f (l+L.k) (r-L.k) := by
  have neg (z : Int) : ¬L.left g z :=
    fun e => (Int.not_le_of_gt none) ((L.dichotomy p).mp ⟨z,e⟩)
  have := L.kp
  constructor
  · intro t lo hi w
    exact neg t (L.past g f t (fun i b c => (same i (by omega) (by omega)).symm) w)
  intro t lo hi w
  exact neg (t+L.k) (L.future g f t (fun i b c => (same i (by omega) (by omega)).symm) w)

theorem Quiet.clear (s : Quiet L f l r)
    (lo : l≤x-3*L.b) (hi : x≤r) : L.clean f x :=
  fun z m e => s.left z (by omega) (by omega) m

theorem blank_extension (p : Least q g) (none : q<L.B) (small : q≤d)
    (same : Same x r f g) (room : x+q+d≤r) : L.virtualPast d f x :=
  L.fieldValid (fun t e => ((Int.not_le_of_gt none)
    ((L.dichotomy p).mp ⟨t,e⟩)).elim) same p small room

end GSH.Orbit
