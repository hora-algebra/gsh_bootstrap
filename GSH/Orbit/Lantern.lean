module

public import GSH.Orbit.Canonical

@[expose] public section

/-!
The microscopic marker rule, with the forward orientation a
specific translation of the backward orientation. Both tests use
the same underlying alphabet.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}


structure Lamp (A : Type) where
  m : Int
  b : Int
  B : Int
  k : Int
  Q : Int
  n : Nat
  marks : Keys.Ranks A B n
  pos : 0<m
  stride : m+1<b
  gap : 12*b<B
  radius : 61*B≤k
  bound : n*B+100*B≤Q
  look : k+12*b≤Q

namespace Lamp
variable (L : Lamp A)
def left (f : Line A) := L.marks.past f
def right (f : Line A) (x : Int) := L.left f (x+L.k)

theorem bp : 0<L.b := by have := L.pos;have := L.stride;omega
theorem spacing : 0<L.B := by have := L.gap;have := L.bp;omega
theorem kp : 0<L.k := by have := L.spacing;have := L.radius;omega
theorem qp : 0<L.Q := by have := L.look;have := L.kp;have := L.bp;omega

theorem past : Prefixes.PastRule L.left L.k := by
  intro f g x same
  exact L.marks.bwd L.spacing f g x
    (fun i lo hi => same i (by have := L.radius;omega) hi)

theorem future : Terminal.FutureRule L.right L.k :=
  L.marks.shifted L.spacing L.radius

theorem bwd (f : Line A) : Spaced (L.left f) L.B :=
  L.marks.bwd_space f

theorem fwd (f : Line A) : Spaced (L.right f) L.B := by
  intro x y b c e
  have := L.bwd f _ _ b c (by omega)
  omega

theorem west (f : Line A) (z i : Int) : L.left (shift f z) i ↔ L.left f (z+i) := by
  have a : Keys.MatchAt (shift f z) f (i-60*L.B-L.B) (z+i-60*L.B-L.B) (22*L.B) := by
    intro v _ _
    unfold shift
    congr 1
    omega
  exact ⟨L.marks.transport L.spacing a,L.marks.transport L.spacing a.flip⟩

theorem east (f : Line A) (z i : Int) : L.right (shift f z) i ↔ L.right f (z+i) := by
  unfold right
  rw [L.west,Int.add_assoc]

theorem periodic (u : Periodic q f) :
    Periodic q (L.left f) ∧ Periodic q (L.right f) := by
  have a := (L.marks.circular L.spacing u).1
  refine ⟨a,?_⟩
  intro x
  unfold right
  rw [show x+q+L.k=x+L.k+q by omega]
  exact a _

theorem dichotomy (u : Least q f) :
    (∃ x, L.left f x) ↔ L.B≤q :=
  L.marks.dichotomy L.spacing u

theorem before {v : Int} (u : Last (L.left (shift f z)) x t)
    (w : v=z+x) : Last (L.left f) v (z+t) := by
  refine ⟨(L.west _ _ _).mp u.1,by have := u.2.1;omega,?_⟩
  intro a p e
  have i := u.2.2 (a-z)
    ((L.west f z _).mpr (by rw [show z+(a-z)=a by omega];exact p)) (by omega)
  omega

theorem after {v : Int} (u : Next (L.right (shift f z)) x t)
    (w : v=z+x) : Next (L.right f) v (z+t) := by
  refine ⟨(L.east _ _ _).mp u.1,by have := u.2.1;omega,?_⟩
  intro a p e
  have i := u.2.2 (a-z)
    ((L.east f z _).mpr (by rw [show z+(a-z)=a by omega];exact p)) (by omega)
  omega

theorem trace {v u : Int} (a : Low p v u f) (e : v=z+l) (g : u=z+r) :
    Low p l r (shift f z) := by
  obtain ⟨q,h,b,c,d,s⟩ := a
  exact ⟨q,shift h z,b,c,d.translate _,fun i lo hi => s _ (by omega) (by omega)⟩

end Lamp
end GSH.Orbit

