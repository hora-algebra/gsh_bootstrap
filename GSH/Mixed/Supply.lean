module

public import GSH.Mixed.Tests

@[expose] public section

/-!
Local existence requirements for completeness. A previous receiving
arm, when present, is fixed on the ambient word. It is not
renegotiated on the next partial prefix. Only contact-sized
service in a prescribed region is requested here.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α V L R : Type} {g : RawScale} {A : Raw α g}
  {J : Tests α V L R} {w : Word α} {i : V ⊕ R} {r : R}
  {p q t u c v : Nat} {a : Region} {barrier : Barrier}

namespace Raw
inductive Placement (A : Raw α g) (w : Word α) : Region → Nat → Nat → Prop
  | low {b : Barrier} {f : GSH.High.Line α} {d x y z : Nat}
      (division : A.Low w b d f x y z) :
      Placement A w (.low b) (A.spot b f d x) (A.spot b f d (x+z*g.period))
  | high {b k c : Nat} (position : High g b k c) :
      Placement A w (.high b) c c

namespace Placement
theorem fits (use : A.Placement w a t u) : a.Fits g t u := by
  cases use with
  | low div => exact div.fits
  | high pos => exact pos.fits

theorem pads (use : A.Placement w a t u) : Iter A.pad (part w t u) := by
  cases use with
  | low div => exact div.pads
  | high pos =>
    simp only [part,Nat.sub_self,List.take_zero]
    exact .nil
end Placement
end Raw

namespace Tests
variable (J)

/-- Right tests at a fixed physical choice. Either the next
factor reaches the true end or it contains at least the stated
inward margin without using any letter after its own end. -/
structure Seen (w : Word α) (u demand : Nat) (r : R) : Prop where
  finalView : J.right r true (w.drop u)
  room : ∀ v, u<v → demand ≤ v → v<w.length → J.right r false (part w u v)

/-- In the low case the preceding physical arm belongs to the
previous selected support. In the high case the observed cut lies
inside the previous high band. On the first factor use time 0. -/
inductive Origin (A : Raw α g) (w : Word α) : Nat → Nat → V ⊕ R → Prop
  | start (x : V) : Origin A w 0 0 (.inl x)
  | arrive {a : Region} {l p : Nat} {r : R}
      (source : (A.layout w).Offers a)
      (placed : A.Placement w a l p)
      (choice : J.coming r=a.hand)
      (positive : p<w.length)
      (observed : J.Seen w p (a.need g w.length) r) :
      Origin A w p (a.need g w.length) (.inr r)

structure Opportunity (A : Raw α g) (w : Word α) (p q : Nat) (i : V ⊕ R) (a : Region) :
    Prop where
  entry : J.Origin A w p q i
  openRegion : (A.layout w).Offers a
  access : a.Access g p
  space : ∀ l u, a.Fits g l u → p<l ∧ q≤l ∧ l≤p+g.limit ∧ u<w.length ∧ l≤u

def Pair (g : RawScale) (w : Word α) (p : Nat) (i : V ⊕ R) (a : Region)
    (t u : Nat) : Prop :=
  ∃ l r, J.leaving l=a.hand ∧ J.coming r=a.hand ∧
    J.left i l (part w p t) ∧ J.Seen w u (a.need g w.length) r

/-- Both statements are for the fixed incoming observation. -/
structure Supply (A : Raw α g) : Prop where
  low : ∀ {w p q i b}, J.Opportunity A w p q i (.low b) →
    ∃ d f x y z, A.Low w b d f x y z ∧
      J.Pair g w p i (.low b) (A.spot b f d x) (A.spot b f d (x+z*g.period))
  high : ∀ {w p q i b}, J.Opportunity A w p q i (.high b) →
    ∃ k c, Raw.High g b k c ∧ J.Pair g w p i (.high b) c c

variable {J}

theorem Supply.place (s : J.Supply A) (o : J.Opportunity A w p q i a) :
    ∃ t u, A.Placement w a t u ∧ J.Pair g w p i a t u := by
  cases a with
  | low b =>
    obtain ⟨d,f,x,y,z,div,arms⟩ := s.low o
    exact ⟨_,_,.low div,arms⟩
  | high b =>
    obtain ⟨k,c,pos,arms⟩ := s.high o
    exact ⟨_,_,.high pos,arms⟩

theorem Origin.intermediate (entry : J.Origin A w p q i)
    (pos : p<t) (room : q≤t) (more : t<w.length) :
    J.incoming i false (part w p t) := by
  cases entry with
  | start => trivial
  | arrive _ _ _ _ obs => exact obs.room _ pos room more

theorem Origin.closes (entry : J.Origin A w p q i) :
    (0<(w.drop p).length ∨ ∃ x, i=.inl x) ∧ J.incoming i true (w.drop p) := by
  cases entry with
  | start x => exact ⟨Or.inr ⟨x,rfl⟩,trivial⟩
  | arrive _ _ _ pos obs => exact ⟨Or.inl (by rw [List.length_drop]; omega),obs.finalView⟩

end Tests
end
end GSH.Mixed
