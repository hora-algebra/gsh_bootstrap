module

public import GSH.Mix.KeyCert
public import GSH.Mix.Sectors

@[expose] public section

/-!
Uniformly bounding the suffix lists in §4.5. In a fixed sector the
pivot is level h for an A source and h+1 for a P source. A single
binary choice determines its reading, except when even this choice
is unnecessary at a crossover. The entry at the crossover and the
first pivot entry will be left free. This gives 2 * |alphabet|^2.
-/

set_option autoImplicit false
namespace GSH.Mix

variable {A B : Type} {p : A → Prop} {q : B → Prop} {m n : Nat}

theorem Small.both (left : Small p m) (right : Small q n) :
    Small (fun z : A × B => p z.1 ∧ q z.2) (m*n) := by
  have product := left.bind (r:=fun x z => ∃ y, q y ∧ (x,y)=z)
    (fun x _ => right.image (fun y => (x,y)))
  exact product.implies fun z hz => ⟨z.1,hz.1,z.2,hz.2,rfl⟩

theorem Small.allpairs (left : Small (fun _ : A => True) m)
    (right : Small (fun _ : B => True) n) :
    Small (fun _ : A × B => True) (m*n) :=
  (left.both right).implies (fun _ _ => ⟨trivial,trivial⟩)

theorem twoBits : Small (fun _ : Bool => True) 2 :=
  ⟨[true,false],Nat.le_refl _,fun b _ => by cases b <;> simp⟩

/-- A finite-valued encoding of an arbitrary family of witnesses,
whose equality implies equality of the recorded observations. -/
theorem Small.record {X : Type} (bound : Small p m)
    (field : X → A) (out : X → B) (valid : ∀ u, p (field u))
    (det : ∀ x y, field x = field y → out x = out y) :
    Small (fun b => ∃ u, out u=b) m := by
  have h : ∀ f, p f → Small (fun b => ∃ u, field u=f ∧ out u=b) 1 := by
    intro f _
    apply Small.unique
    rintro x y ⟨u,e,a⟩ ⟨v,g,b⟩
    exact a.symm.trans ((det _ _ (e.trans g.symm)).trans b)
  have t := bound.bind (r:=fun f b => ∃ u, field u=f ∧ out u=b) h
  rw [Nat.mul_one] at t
  exact t.implies fun b ⟨u,e⟩ => ⟨_,valid u,u,rfl,e⟩

namespace Moving

variable {w w' : Int → Prop} {U V snap x y ρ : Int} {a b : Reading}

/-- A reading uses no letters before its lower query and after the
forward observation window from the cap. -/
theorem Reads.transport (r : Reads w U snap ρ x a) (p : 0<ρ)
    (same : ∀ z, x-ρ≤z → z<U → (w z ↔ w' z)) :
    Reads w' U snap ρ x a := by
  have lo := r.first.lo
  have hi := r.first.hi
  refine ⟨⟨lo,hi,?_,?_⟩,?_,?_,r.repEq⟩
  · intro lt
    exact (same _ (by omega) lt).mp (r.first.hit lt)
  · intro z mark ge
    by_cases lt : z<U
    · exact r.first.least _ ((same z (by omega) lt).mpr mark) ge
    omega
  · intro h
    obtain ⟨hit,l,u⟩ := r.backHit h
    exact ⟨(same _ l (by omega)).mp hit,l,u⟩
  intro h z mark l
  by_cases lt : z<U
  · exact r.noBack h z ((same z l lt).mpr mark) l
  omega

/-- Translating a reading changes its two coordinates and nothing else. -/
def localize (a : Reading) (v : Int) : Reading :=
  ⟨a.answer-v,a.rep-v,a.back⟩

theorem Reads.localize (r : Reads w U U ρ x a) (v : Int) :
    Reads (fun z => w (v+z)) (U-v) (U-v) ρ (x-v) (Moving.localize a v) := by
  have lo := r.first.lo
  have hi := r.first.hi
  unfold Moving.localize
  refine ⟨⟨by dsimp;omega,by dsimp;omega,?_,?_⟩,?_,?_,?_⟩
  · intro lt
    dsimp at lt ⊢
    rw [show v+(a.answer-v)=a.answer by omega]
    exact r.first.hit (by omega)
  · intro z mark ge
    have := r.first.least _ mark (by omega)
    dsimp
    omega
  · intro h
    obtain ⟨hit,l,u⟩ := r.backHit h
    dsimp
    rw [show v+(a.rep-v)=a.rep by omega]
    exact ⟨hit,by omega,by omega⟩
  · intro h z hz l
    have := r.noBack h _ hz (by omega)
    omega
  intro h
  have := r.repEq h
  dsimp
  split <;> split at this <;> omega

structure Window (w w' : Int → Prop) (U ρ x y : Int) : Prop where
  pos : 0<ρ
  close : Near ρ x y
  gap : Spaced w ρ
  common : ∀ z, y-ρ≤z → z<U → (w' z ↔ w z)

theorem Window.det (s : Window w w' U ρ x y)
    (r : Reads w U U ρ x a) (r' : Reads w' U U ρ y b)
    (e : a.back=b.back) : a=b :=
  r.eq_of_back (r'.transport s.pos s.common) s.gap s.close e

theorem Window.single (s : Window w w' U ρ x y)
    (r : Reads w U U ρ x a) (r' : Reads w' U U ρ y b)
    (e : x=y) : a=b := by
  have rb := r'.transport s.pos s.common
  rw [←e] at rb
  exact r.unique rb s.gap ⟨by have := s.pos;omega,by have := s.pos;omega⟩

structure Suffix (X A : Type) where
  marks : X → Nat → Int → Prop
  cap : X → Nat → Int
  rad : Nat → Int
  path : X → Path
  entry : X → Nat → A

variable {X : Type}

/-- k is the first actual reading. j is the crossover, with j=0
or j>n used to denote an absent crossover on a positive range.
Only the reading at j must be absolute regardless of the previous
answer and the movement of the physical cut. -/
structure Sector (s : Suffix X A) (k j n : Nat) : Prop where
  read : ∀ u i, k≤i → i≤n →
    Reads (s.marks u i) (s.cap u i) (s.cap u i) (s.rad i)
      ((s.path u).ref i) ((s.path u).atLevel i)
  fixed : ∀ u v i, k≤i → i≤n → s.cap u i=s.cap v i
  nearby : ∀ u v i, k≤i → i≤n → i≠j →
    Window (s.marks u i) (s.marks v i) (s.cap u i) (s.rad i)
      ((s.path u).ref i) ((s.path v).ref i)
  absolute : k≤j → j≤n → ∀ u v, (s.path u).atLevel j=(s.path v).atLevel j
  next : ∀ u v i, k≤i → i<n → i+1≠j →
      (s.path u).atLevel i=(s.path v).atLevel i →
      (s.path u).ref (i+1)=(s.path v).ref (i+1)
  product : ∀ u v i, k≤i → i<n → i+1≠j →
      (s.path u).atLevel i=(s.path v).atLevel i →
      (s.path u).atLevel (i+1)=(s.path v).atLevel (i+1) →
      s.entry u (i+1) = s.entry v (i+1)

variable {s : Suffix X A} {u v : X} {i j k : Nat}

theorem Sector.track (z : Sector s k j n)
    (bit : ((s.path u).atLevel k).back=((s.path v).atLevel k).back)
    (lo : k≤i) (hi : i≤n) :
    (s.path u).atLevel i=(s.path v).atLevel i := by
  induction i with
  | zero =>
    by_cases cross : 0=j
    · exact cross.symm ▸ z.absolute (by omega) (by omega) u v
    have e := z.read v 0 lo hi
    rw [←z.fixed u v 0 lo hi] at e
    exact (z.nearby u v 0 lo hi cross).det (z.read _ _ lo hi) e
      (by rw [show k=0 by omega] at bit; exact bit)
  | succ i ih =>
    by_cases cross : i+1=j
    · exact cross.symm ▸ z.absolute (by omega) (by omega) u v
    have e := z.read v _ lo hi
    rw [←z.fixed u v _ lo hi] at e
    have a := z.nearby u v _ lo hi cross
    by_cases init : i+1=k
    · exact a.det (z.read _ _ lo hi) e (by rw [←init] at bit; exact bit)
    exact a.single (z.read _ _ lo hi) e (z.next u v i (by omega) hi cross
      (ih (by omega) (by omega)))

def Suffix.record (s : Suffix X A) (k n : Nat) (blank : A) (u : X) (i : Nat) :=
  if k≤i ∧ i≤n then s.entry u i else blank

theorem Sector.list (z : Sector s k j n)
    (blank : A) (size : Small (fun _ : A => True) m) :
    Small (fun f => ∃ u, s.record k n blank u=f) (2*(m*m)) := by
  apply (twoBits.allpairs (size.allpairs size)).record
     (fun u => (((s.path u).atLevel k).back,s.entry u k,s.entry u j))
     (s.record k n blank) (fun _ => trivial)
  intro u v same
  simp only [Prod.mk.injEq] at same
  funext i
  unfold Suffix.record
  split
  · rename_i valid
    by_cases cross : i=j
    · exact cross.symm ▸ same.2.2
    by_cases start : i=k
    · exact start.symm ▸ same.2.1
    cases i with
    | zero => omega
    | succ i =>
      exact z.product u v i (by omega) valid.2 cross
        (z.track same.1 (by omega) (by omega)) (z.track same.1 valid.1 valid.2)
  rfl

end Moving
end GSH.Mix
