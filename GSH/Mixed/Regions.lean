module

public import Std

@[expose] public section

/-!
Raw layout of Chapter 29. A barrier is either a support of
top at least 1000 (bulky), or a remaining hard support. Its
extent includes the incomplete end copies. The layout does
not use any votes, controls or observer values.
-/
set_option autoImplicit false
namespace GSH.Mixed

structure RawScale where
  d : Nat
  base : Nat
  turns : Nat
  G : Nat
  positive : 0 < d
  thick : 10*d < base
  room : 10000*base*d ≤ G

namespace RawScale
variable (g : RawScale)

def exposure := (g.turns+2000)*g.base*g.d
def limit := 1000*g.G+10*g.exposure

theorem big : 10000*g.base ≤ g.G :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ g.positive) g.room

theorem gap : 0 < g.G := by
  have := g.big
  have := g.thick
  omega

end RawScale

structure Barrier where
  bulky : Bool
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

namespace Barrier
variable {g : RawScale} {N : Nat} {A B : Barrier}

/-- The bounds use natural endpoints. Only the displayed
part of the count lemma and the short-overlap property are
needed by the layout proof. -/
structure Sized (g : RawScale) (N : Nat) (A : Barrier) : Prop where
  within : A.hi ≤ N
  thick : A.lo+10*g.base ≤ A.hi
  narrow : A.bulky=false → A.hi ≤ A.lo+g.G

def Ordered (g : RawScale) (A B : Barrier) := A.hi ≤ B.lo+2*g.d

theorem Sized.increasing (a : A.Sized g N) (b : B.Sized g N)
    (h : Ordered g A B) : A.lo < B.lo ∧ A.hi < B.hi := by
  have := g.thick
  have := a.thick
  have := b.thick
  unfold Ordered at h
  omega

def Separate (g : RawScale) (A B : Barrier) : Prop :=
  A.hi+10*g.G ≤ B.lo ∨ B.hi+10*g.G ≤ A.lo

theorem Separate.forward (s : Separate g A B) (a : A.Sized g N)
    (b : B.Sized g N) (h : Ordered g A B) : A.hi+10*g.G ≤ B.lo := by
  have := a.increasing b h
  have := b.thick
  unfold Separate at s
  omega

def Exterior (g : RawScale) (N : Nat) (A : Barrier) : Prop :=
  10*g.G ≤ A.lo ∧ A.hi+10*g.G ≤ N
end Barrier

structure Layout (g : RawScale) (N : Nat) where
  barriers : List Barrier
  sized : ∀ A, A ∈ barriers → A.Sized g N
  ordered : barriers.Pairwise (Barrier.Ordered g)

/-- A low interval or a raw high band of length 20G. -/
inductive Region where
  | low (A : Barrier)
  | high (start : Nat)
  deriving DecidableEq, Repr

namespace Region
variable (g : RawScale)

/-- Earliest permitted beginning of the current factor is
unrestricted. This is a bound on its *latest* permitted start. -/
def Access (p : Nat) : Region → Prop
  | .low a => if a.bulky then p=0 ∨ p+g.base ≤ a.lo else p+3*g.G ≤ a.lo
  | .high b => p ≤ b

/-- Receiving data must be available by this point in the
following ordinary factor, with end observations when needed. -/
def need (N : Nat) : Region → Nat
  | .low a => if a.bulky then min N (a.hi+g.base) else a.hi+3*g.G
  | .high b => b+20*g.G

def Fits (l r : Nat) : Region → Prop
  | .low a =>
    a.lo+10*g.base ≤ l ∧ l ≤ r ∧ r+10*g.base ≤ a.hi ∧
    l ≤ a.lo+g.exposure ∧ a.hi ≤ r+g.exposure
  | .high b => b+8*g.G ≤ l ∧ l=r ∧ r ≤ b+12*g.G

end Region

namespace Layout
open Barrier
variable {g : RawScale} {N : Nat} (W : Layout g N)

/-- High bands have no bulky supports, other hards, deletions
or seals. Small low arms have a full guard on either side
and no nearby bulky support. -/
def Offers : Region → Prop
  | .low a => a ∈ W.barriers ∧ (a.bulky=false →
      Exterior g N a ∧ ∀ b, b ∈ W.barriers → b.bulky → Separate g a b)
  | .high p => p+20*g.G ≤ N ∧ ∀ a, a ∈ W.barriers →
      a.hi ≤ p ∨ p+20*g.G ≤ a.lo

/-- The region is fixed before the cut, which can depend
on the calculation so far. No scalar, sign or receipt occurs
in this predicate, even in the recursive argument. -/
inductive Route : Nat → Nat → Prop
  | done {p q : Nat} (start : p < N ∨ p=0)
      (demand : q ≤ N) (short : N ≤ p+g.limit) : Route p q
  | step {p q : Nat} {a : Region} (openRegion : W.Offers a)
      (access : a.Access g p) (positions : ∀ l r, a.Fits g l r →
        p<l ∧ q≤l ∧ l≤p+g.limit ∧ r<N ∧ l≤r)
      (further : ∀ l r, a.Fits g l r → Route r (a.need g N)) :
      Route p q
end Layout
end GSH.Mixed
