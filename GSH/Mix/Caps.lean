module

public import GSH.Mix.Columns

@[expose] public section

/-!
The simultaneous sector law applied to the *physical* cap formula
of (4.5). Only the chosen error, the two proposed remainders and the
actual target remainder are held constant. Witness and source left
values may vary independently throughout the sector.
-/

set_option autoImplicit false
namespace GSH.Mix.Caps
open GSH.Mix.Carry GSH.Mix.Sectors

structure Data (X : Type) where
  c : Clock
  m : Nat
  level : Nat → Nat
  D : Int
  base : Nat → Int
  origin : Int
  total : Int
  error : Int
  rem : Int
  α : Int
  targetRem : Int
  src : X → Int
  tar : X → Int

variable {X : Type}

namespace Data

def cut (e : Data X) (x : X) := e.origin+e.D*e.tar x+e.targetRem
def input (e : Data X) (x : X) := e.src x-e.tar x
def actual (e : Data X) (x : X) := e.total+e.error+e.input x

noncomputable def cap (e : Data X) (x : X) (i : Nat) :=
  e.cut x + e.D*(e.base i+read e.c e.m (e.level i) (e.actual x)-e.src x)+e.rem-e.α

def frame (e : Data X) (j : Nat) (x : X) (i : Nat) :=
  if i<j then e.cut x else 0

noncomputable def location (e : Data X) (j : Nat) (x : X) (i : Nat) :=
  e.cap x i-e.frame j x i

variable (e : Data X) {k j n h t z : Nat}

theorem absolute {x y : X} {i : Nat}
    (agree : read e.c e.m (e.level i) (e.actual x) - e.input x =
      read e.c e.m (e.level i) (e.actual y) - e.input y) :
    e.cap x i=e.cap y i := by
  have same := congrArg (fun d => e.D*d) agree
  unfold cap cut
  unfold input at same
  grind

theorem relative {x y : X} {i : Nat} {a : Int}
    (agree : read e.c e.m (e.level i) (e.actual x) - (e.src x-a) =
      read e.c e.m (e.level i) (e.actual y) - (e.src y-a)) :
    e.cap x i-e.cut x=e.cap y i-e.cut y := by
  have same := congrArg (fun d => e.D*d) agree
  unfold cap
  grind

/-- All absolute, covering any ordinary target and the case when a
late target has already been passed at the pivot. -/
theorem absolute_parts (order : 0<h) (size : h≤e.m)
    (levels : ∀ i, k≤i → i≤n → h≤e.level i ∧ e.level i≤e.m)
    (room : e.c.lost e.m+1<e.c.b 0)
    {L : Int} (width : ∀ x, L≤e.input x ∧ e.input x-L<e.c.w h-e.c.lost e.m) :
    ∃ color : X → Bool × Bool, ∀ x y, color x=color y →
      ∀ i, k≤i → i≤n → e.location 0 x i=e.location 0 y i := by
  have below := e.c.more size
  obtain ⟨color,parts⟩ := four e.c order (Nat.le_refl h) (Nat.le_refl h) size room
    (fun _ a b => False.elim (by omega)) (e.total+e.error)
    e.input e.input L L (fun x => ⟨0,by simp⟩) width (fun x => by have := width x;omega)
  refine ⟨color,?_⟩
  intro x y same i left right
  obtain ⟨lo,hi⟩ := levels i left right
  simpa [location,frame] using e.absolute ((parts x y same).1 (e.level i) lo hi)

/-- A lower guard constant is the only rigidity required on the
target side. Before the crossover use coordinates relative to the cut.
At and above it the formula switches to absolute coordinates. -/
theorem crossover_parts (order : 0<h) (hz : h≤z) (zt : z≤t) (size : t≤e.m)
    (room : e.c.lost e.m+1<e.c.b 0)
    (ordinary : ∀ i, z≤i → i<t → e.c.skip i=0)
    (earlier : ∀ i, k≤i → i≤n → i<j → h≤e.level i ∧ e.level i≤z)
    (later : ∀ i, k≤i → i≤n → j≤i → t≤e.level i ∧ e.level i≤e.m)
    {a L U : Int} (guard : ∀ x, ∃ m, e.tar x=a+m*e.c.w z)
    (width : ∀ x, L≤e.input x ∧ e.input x-L<e.c.w t-e.c.lost e.m)
    (lower : ∀ x, U≤e.src x-a ∧ e.src x-a-U<e.c.w h-e.c.lost z) :
    ∃ color : X → Bool × Bool, ∀ x y, color x=color y →
      ∀ i, k≤i → i≤n → e.location j x i=e.location j y i := by
  have bridge : ∀ x, ∃ m, e.src x-a=e.input x+m*e.c.w z := by
    intro x
    obtain ⟨b,hb⟩ := guard x
    exact ⟨b,by unfold input; omega⟩
  obtain ⟨color,parts⟩ := four e.c order hz zt size room ordinary (e.total+e.error)
    e.input (fun x => e.src x-a) L U bridge width lower
  refine ⟨color,?_⟩
  intro x y same i left right
  unfold location frame
  by_cases lo : i<j
  · obtain ⟨l,h⟩ := earlier i left right lo
    rw [ite_eq_left lo,ite_eq_left lo]
    exact e.relative ((parts x y same).2 (e.level i) l h)
  obtain ⟨l,h⟩ := later i left right (by omega)
  rw [ite_eq_right lo,ite_eq_right lo,e.absolute ((parts x y same).1 (e.level i) l h)]

/-- Actual contact has the genuine relative caps under the one true
error, simultaneously at every level. -/
theorem genuine {x : X} {p t : Int}
    (position : e.cut x=p+e.D*e.src x+e.α)
    (true : e.actual x%e.c.w e.m=t%e.c.w e.m) :
    ∀ i, e.level i≤e.m →
      e.cap x i=p+e.D*(e.base i+read e.c e.m (e.level i) t)+e.rem := by
  intro i h
  have transfer := project e.c h (Nat.le_refl e.m)
    ((equation e.c e.m (e.actual x)).2.trans true)
  unfold cap
  rw [position,transfer]
  grind

end Data
end GSH.Mix.Caps
