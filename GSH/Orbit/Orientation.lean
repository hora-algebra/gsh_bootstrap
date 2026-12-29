module

public import GSH.Orbit.Lantern

@[expose] public section

/-!
On a large circle, the aligned gap is blocked in both
orientations. A nearby interval of m consecutive gaps is
admissible for shifted trials. It remains blocked in the
ordinary right orientation.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

namespace Lamp
variable (L : Lamp A)


def clean (f : Line A) (x : Int) :=
  ∀ u, L.left f u → ¬(x-3*L.b≤u ∧ u≤x)

def thick (f : Line A) (x : Int) :=
  ¬Low L.Q (x-400*L.Q) x f

structure Seat (f : Line A) (q z t x : Int) : Prop where
  last : Last (L.left f) x z
  clear : L.clean f x
  next : Next (L.right f) x t
  positive : 0<(t-x)%L.b
  narrow : (t-x)%L.b≤L.m
  fast : x-z≤12*L.b
  shortL : x-z<q
  shortR : t-x<q

structure Orientation (f : Line A) (q c d : Int) : Prop where
  stride : 0<d ∧ d+L.m≤12*L.b
  excluded : ∃ z t,
    L.left f z ∧ c-3*L.b≤z ∧ z≤c ∧ c-q≤z-L.k ∧
    Next (L.right f) c t ∧ t+L.k≤c+q ∧ (t-c)%L.b=0
  bad : L.thick f c
  permitted : ∃ z t, ∀ x, c+d≤x → x<c+d+L.m →
    L.Seat f q z t x ∧ t+L.k≤x+q ∧ L.thick f x

theorem find (u : Least q f) (large : L.Q<q) :
    ∃ c d, L.Orientation f q c d := by
  obtain ⟨z,a,c,t,h,s,bad,w⟩ := L.marks.alignment (k:=L.k) L.spacing L.bound u large
    (by have := L.look;omega) L.pos (by have := L.stride;omega : L.m<L.b) L.gap
  have ar := s.aligned
  have rg := s.window
  have := L.kp
  refine ⟨c,a-c,⟨by have := L.bp;omega,by omega⟩,?_,bad,z,h,?_⟩
  · exact ⟨z,t,s.past_visible.2,by omega,ar.1,s.past_visible.1,s.future,
      s.future_visible,s.forbidden⟩
  intro x lo hi
  obtain ⟨_,_,v,k,e,b,w₁,w₂⟩ := s.permitted x (by omega) (by omega)
  exact ⟨⟨v,k,e,w₁,w₂,by omega,by have := L.look;omega,by omega⟩,b,w x (by omega) (by omega)⟩

theorem clean_move {L : Lamp A} (e : L.clean (shift f i) x) :
    L.clean f (i+x) := by
  intro u h b
  apply e (u-i) ((L.west f i _).mpr (by rw [show i+(u-i)=u by omega];exact h))
  omega

theorem thick_move {L : Lamp A} (e : L.thick (shift f i) x) :
    L.thick f (i+x) := by
  intro w
  exact e (trace w (by omega) rfl)

theorem Seat.move {L : Lamp A} (e : L.Seat (shift f i) q z t x) :
    L.Seat f q (i+z) (i+t) (i+x) := by
  have s : i+t-(i+x)=t-x := by omega
  exact ⟨L.before e.last rfl,clean_move e.clear,L.after e.next rfl,
    by rw [s];exact e.positive,by rw [s];exact e.narrow,
    by have := e.fast;omega, by have := e.shortL;omega,by have := e.shortR;omega⟩

theorem Orientation.move {L : Lamp A} (e : L.Orientation (shift f i) q c d) :
    L.Orientation f q (i+c) d := by
  refine ⟨e.stride,?_,thick_move e.bad,?_⟩
  · obtain ⟨z,t,a,b,h,j,k,v,w⟩ := e.excluded
    exact ⟨i+z,i+t,(L.west _ _ _).mp a,by omega,by omega,by omega,
      L.after k rfl,by omega,by rw [show i+t-(i+c)=t-c by omega];exact w⟩
  obtain ⟨z,t,w⟩ := e.permitted
  refine ⟨i+z,i+t,?_⟩
  intro x lo hi
  obtain ⟨s,h,bad⟩ := w (x-i) (by omega) (by omega)
  have a := s.move
  have b := thick_move bad
  rw [show i+(x-i)=x by omega] at a b
  exact ⟨a,by omega,b⟩

end Lamp
end GSH.Orbit
