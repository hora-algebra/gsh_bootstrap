module

public import GSH.Compare.Kinds

@[expose] public section

/-!
The short signatures A, B, F, G (here named A, R, F, Z),
and the two relevant families of unequal long tags C, D.
The group used for a right statement is the actual one,
fixed across all coordinates.
-/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

abbrev Vector (D E G : Type) := Recipe D E G → Int

def permits (r : Recipe D E G) : Int → Prop := r.2.permit

variable {x y z : Vector D E G} {r : Recipe D E G}

def A (d : D) (z : Vector D E G) :=
  ∀ l k, High.tested k → ∃ e u v,
    (Low.pair d e l).L u ∧ High.permit k v ∧ Close B 110 (u+v) (z (l,k))

def R (e : E) (z : Vector D E G) :=
  ∀ l k, ∃ d v, (Low.pair d e l).R v ∧ Close B 3 v (z (l,k))

def F (z : Vector D E G) :=
  ∀ l k, High.tested k → ∃ u v,
    High.permit k u ∧ High.permit k v ∧ Close B 110 (u+v) (z (l,k))

def Z (g : G) (z : Vector D E G) :=
  ∀ l k, ∃ v, (High.pair g k).R v ∧ Close B 3 v (z (l,k))

def C (d : D) (g : G) (z : Vector D E G) :=
  ∀ l k, ∃ e u v,
    (Low.pair d e l).L u ∧ (High.pair g k).R v ∧ Close B 2 (u+v) (z (l,k))

def Cross (g : G) (e : E) (z : Vector D E G) :=
  ∀ l k, ∃ d u v,
    (High.pair g k).L u ∧ (Low.pair d e l).R v ∧ Close B 2 (u+v) (z (l,k))

def lhs (a : Letter D E G) (x : Vector D E G) :=
  ∀ r, (pair r a).L (x r)

def rhs (a : Letter D E G) (y : Vector D E G) :=
  ∀ r, (pair r a).R (y r)

def tested (y : Vector D E G) :=
  ∀ l k, High.tested k → ∃ v, High.permit k v ∧ Close B 100 v (y (l,k))

def near (x y z : Vector D E G) :=
  ∀ r, Close B 2 (x r+y r) (z r)

theorem add_left {u v p b s : Int} (c : Close b s v p) :
    Close b s (u+v) (u+p) := by
  obtain ⟨e,h,k,f⟩ := c
  refine ⟨e,h,k,?_⟩
  rw [Int.add_assoc,Int.add_emod,f,←Int.add_emod]

theorem tested.zero : tested (fun _ : Recipe D E G => 0) := by
  intro l k _
  exact ⟨0,High.zero k,0,by decide,by decide,rfl⟩

namespace near
variable (n : near x y z)

include n in
theorem lowPass (l : lhs (.inl (d,e)) x) (p : tested y) : A d z := by
  intro i k h
  obtain ⟨v,good,c⟩ := p i k h
  exact ⟨e,x (i,k),v,l (i,k),good,Multiple.loosen (by decide)
    ((add_left c).trans (n (i,k)))⟩

include n in
theorem quietPass (l : ∀ r, High.permit r.2 (x r))
    (p : tested y) : F z := by
  intro i k h
  obtain ⟨v,good,c⟩ := p i k h
  exact ⟨x (i,k),v,l (i,k),good,Multiple.loosen (by decide)
    ((add_left c).trans (n (i,k)))⟩

include n in
theorem rightOnly (l : ∀ r, x r=0) (p : rhs (.inl (d,e)) y) : R e z := by
  intro i k
  exact ⟨d,y (i,k),p (i,k),Multiple.loosen (by decide : (2:Int)≤3)
    (by simpa [l] using n (i,k))⟩

include n in
theorem passive (l : ∀ r, x r=0) (p : rhs (.inr g) y) : Z g z := by
  intro i k
  exact ⟨y (i,k),p (i,k),Multiple.loosen (by decide : (2:Int)≤3)
    (by simpa [l] using n (i,k))⟩

include n in
theorem lowHigh (l : lhs (.inl (d,e)) x) (p : rhs (.inr g) y) : C d g z :=
  fun i k => ⟨e,x (i,k),y (i,k),l (i,k),p (i,k),n (i,k)⟩

include n in
theorem highLow (l : lhs (.inr g) x) (p : rhs (.inl (d,e)) y) : Cross g e z :=
  fun i k => ⟨d,x (i,k),y (i,k),l (i,k),p (i,k),n (i,k)⟩

end near

theorem admits (l : lhs (.inr g) x) (r : Recipe D E G) :
    High.permit r.2 (x r) :=
  High.admits (g:=g) (l r)
end
end GSH.Compare

