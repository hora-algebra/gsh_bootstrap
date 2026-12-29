module

public import GSH.Multiple.Both

@[expose] public section

/-!
The auxiliary tests for the fine report. The bit words of the
one-stage report already have the required ordered-bit property.
There is no growth of the fine tag type when the two layers for
each group are attached to it.
-/
set_option autoImplicit false
namespace GSH.FineSignal
open Pack Signals Count

structure Scheme (L H D : Type) (r : Int) where
  owner : L → H
  all : Listed L
  groups : Listed H
  pos : 2≤r
  G : Layout (L × Fin 7) D r 0
  pal : Palette L (2*r)

variable {L H D : Type} {r : Int}

theorem build (owner : L → H) (l : Listed L) (h : Listed H) (d : Listed D)
    (p : 2≤r) : Nonempty (Scheme L H D r) := by
  obtain ⟨G⟩ := layout (l.prod (Listed.fin 7)) d (δ:=r) (by omega) 0
  obtain ⟨pal⟩ := palette l (δ:=2*r) (by omega)
  exact ⟨owner,l,h,p,G,pal⟩

namespace Scheme
variable (S : Scheme L H D r)
abbrev T := S.G.T
abbrev I := H × Bool × S.G.J
abbrev X := Vec S.I
def label (t : S.T) := (S.G.lab t).1
def group (t : S.T) := S.owner (S.label t)
theorem indices : Listed S.I := S.groups.prod (Multiple.bools.prod (Listed.fin _))
theorem zero : Digit S.pal.B 0 := ⟨Int.le_refl _,S.pal.pos⟩

open Classical in
noncomputable def slot (t : S.T) (i : S.I) : Sides S.pal.B :=
  if i.1=S.group t then
    if S.G.A.bits t i.2.2 then Sides.right (S.pal.digit (S.label t))
    else Sides.left S.zero
  else if i.2.1 then Sides.left S.zero else Sides.right S.zero

def left (t : S.T) (x : S.X) := ∀ i, (S.slot t i).L (x i)
def right (t : S.T) (y : S.X) := ∀ i, (S.slot t i).R (y i)

theorem full (t : S.T) (z : S.X) (legal : ∀ i, Digit S.pal.B (z i)) :
    ∃ x y, S.left t x ∧ S.right t y ∧ valSum x y=z := by
  have all (i : S.I) := (S.slot t i).full (legal i)
  exact ⟨fun i => (all i).choose,fun i => (all i).choose_spec.choose,
    fun i => (all i).choose_spec.choose_spec.1,
    fun i => (all i).choose_spec.choose_spec.2.1,
    funext fun i => (all i).choose_spec.choose_spec.2.2⟩

variable {S} {t u : S.T} {x y : S.X} {g : H} {b : Bool} {i : S.G.J}

theorem primaryL (l : S.left t x) (bit : S.G.A.bits t i=false) :
    x (S.group t,b,i)=0 := by
  have e := l (S.group t,b,i)
  simp only [slot,bit,Bool.false_eq_true,↓reduceIte] at e
  exact e

theorem primaryR (h : S.right u y) (bit : S.G.A.bits u i=true) :
    y (S.group u,b,i)=S.pal.mark (S.label u) := by
  have e := h (S.group u,b,i)
  simp only [slot,bit,↓reduceIte] at e
  exact e

theorem foreignL (l : S.left t x) (away : g≠S.group t) (i : S.G.J) :
    x (g,true,i)=0 := by
  have e := l (g,true,i)
  simp only [slot,away,↓reduceIte] at e
  exact e

theorem foreignR (h : S.right u y) (away : g≠S.group u) (i : S.G.J) :
    y (g,false,i)=0 := by
  have e := h (g,false,i)
  simp only [slot,away,Bool.false_eq_true,↓reduceIte] at e
  exact e

end Scheme
end GSH.FineSignal
