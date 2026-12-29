module

public import GSH.Orbit.Selection

@[expose] public section

/-!
The actual sparse tests and the one-copy obstruction. A right
test checks only a future marker within the raw period cutoff.
An ordinary test blocks all of the shifted directions on a
large circle as soon as one full copy is still present.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

namespace Lamp
variable (L : Lamp A)


def reject (d a : Int) (f : Line A) (x : Int) :=
  ∀ t, Next (L.right f) x t → t≤x+d → a<(t-x)%L.b

def virtualPast (d : Int) (f : Line A) (x : Int) :=
  ¬Prefixes.fails L.left f d (5*d) L.b x

def tests (d a : Int) (f : Line A) (x : Int) :=
  L.clean f x ∧ L.reject d a f x ∧ L.virtualPast d f x

theorem noWest (large : L.Q<q) (p : Least q g) (a : L.enters q g x)
    (same : Same (x-q) x f g) : ¬ L.clean f x := by
  obtain ⟨z,t,e,b,c,m,_⟩ := (L.start_marker p large a).excluded
  exact fun clear => clear z
    (L.past _ _ _ (fun i lo hi => same i (by omega) (by omega)) e) ⟨b,c⟩

theorem noEast (large : L.Q<q) (p : Least q g) (a : L.enters q g x)
    (same : Same x (x+q) f g) (small : q≤d) : ¬ L.reject d 0 f x := by
  obtain ⟨z,t,_,_,_,_,next,m,eq⟩ := (L.start_marker p large a).excluded
  have seen := Terminal.actual_next L.future next same m
  intro test
  have := test t seen (by have := L.kp;omega)
  omega

theorem noOrdinary (large : L.Q<q) (p : Least q g) (a : L.allowed q g x i)
    (same : Same x (x+q) f g) (small : q≤d) : ¬ L.reject d L.m f x := by
  obtain ⟨_,_,_,z,t,s,m⟩ := L.permitted p large a
  have seen := Terminal.actual_next L.future s.next same m
  intro test
  have := test t seen (by have := L.kp;omega)
  have := s.narrow
  omega

theorem terminal (large : L.Q<q) (p : Least q g) (a : L.allowed q g x i)
    (same : Same x r f g) (small : q≤d) (test : L.reject d L.m f x) :
    r-x<q := by
  by_cases e : r-x<q
  · exact e
  exact (L.noOrdinary large p a (fun j lo hi => same j lo (by omega)) small test).elim

theorem pastValid (same : Same l x f g) (width : l≤x-L.k-3*L.b) (h : L.clean g x) :
    L.clean f x := by
  intro z e b
  exact h z (L.past _ _ _ (fun j lo hi => (same j (by omega) (by omega)).symm) e) b

theorem fieldValid (h : L.clean g x) (same : Same x r f g)
    (p : Least q g) (small : q≤d) (room : x+q+d≤r) :
    L.virtualPast d f x := by
  rintro ⟨h',p',t,a,b,c,w⟩
  have pv := a.least.1
  have sq := a.size
  have pq := p.1
  have eq : h'=g := fine_wilf (l:=x) (r:=x+q+d)
    pv p.1 a.least.2.1 p.2.1 (by omega)
    (fun j lo hi => (a.agrees j lo (by omega)).symm.trans (same j lo (by omega)))
  subst h'
  exact h t w ⟨b,c⟩

theorem selected {z t : Int} (h : L.Seat g q z t x)
    (p : Least q g) (small : q≤d) (same : Same l r f g)
    (warm : l≤x-L.k-12*L.b) (room : x+q+d+L.k≤r) :
    L.tests d 0 f x ∧ Last (L.left f) x z ∧ Next (L.right f) x t := by
  have pq := p.1
  have comp : Same x r f g := fun j lo hi =>
    same j (by have := L.kp;have := L.bp;omega) hi
  have ne := Terminal.actual_next L.future h.next comp (by have := h.shortR;omega)
  refine ⟨⟨L.pastValid (fun j lo hi => same j lo (by have := L.kp;omega)) (by have := L.bp;omega) h.clear,
    ?_,L.fieldValid h.clear comp p small (by have := L.kp;omega)⟩,?_,ne⟩
  · intro y e _
    rw [Mix.Aligned.next_unique e ne]
    exact h.positive
  have cl := h.last
  have seen : l≤z-L.k := by have := h.fast;have := L.bp;omega
  have mark := L.past f g z (fun j lo hi => same j (by omega) (by have := cl.2.1;omega)) cl.1
  refine ⟨mark,cl.2.1,?_⟩
  intro y e le
  by_cases fk : y≤z
  · exact fk
  exact cl.2.2 y (L.past _ _ _ (fun j lo hi => (same j (by omega) (by omega)).symm) e) le

end Lamp
end GSH.Orbit
