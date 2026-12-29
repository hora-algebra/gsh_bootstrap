module

public import GSH.Beacon.Budget
public import GSH.Mixed.Core.Opportunity

@[expose] public section

/-!
A common list of actual weak targets on the protected subword.
The numerical index orders the targets of each fixed orientation.
Omissions are charged to indices, without charging the number
of earlier or later physical tests of that same target.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Opportunity Recall Counter

structure Catalog (p : Param) where
  actual : Nat → Prop
  goal : Nat → Target p
  place : Nat → Nat

def distance (x y d : Nat) := x≤y+d ∧ y≤x+d

theorem distance.add {x y z d e : Nat} (a : distance x y d) (b : distance y z e) :
    distance x z (d+e) :=
  by unfold distance at *; omega

def reach (k : Nat) := 100*width k+radius k

namespace Catalog
variable (C : Catalog p) (T : Tables p)

def other (δ k t a b : Nat) :=
  C.actual b ∧ distance t (C.place b) (reach k*δ) ∧ (C.goal a).sign=(C.goal b).sign

def test (δ k t a : Nat) (gone : Nat → Prop) :=
  C.actual a ∧ distance t (C.place a) (radius k*δ) ∧
  Mix.Small gone 20 ∧ ∀ b, C.other δ k t a b → ¬gone b →
    (a<b → T.tests (C.goal a) (C.goal b).ahead) ∧
    (b<a → T.past (C.goal a) (C.goal b).back)

def loss (δ k t : Nat) := ∃ a gone, C.test T δ k t a gone

structure Cites (δ k t : Nat) (i : Target p)
    (W : Back p → Prop) (Z : Ahead p → Prop) where
  a : Nat
  real : C.actual a
  names : C.goal a=i
  near : distance t (C.place a) (radius k*δ)
  skip : Nat → Prop
  cheap : Mix.Small skip 20
  past : ∀ b, C.other δ k t a b → ¬skip b → b<a → W (C.goal b).back
  future : ∀ b, C.other δ k t a b → ¬skip b → a<b → Z (C.goal b).ahead

theorem Cites.lost {C : Catalog p} {T : Tables p} {δ k t : Nat}
    {i : Target p} {W : Back p → Prop} {Z : Ahead p → Prop}
    (w : C.Cites δ k t i W Z) (e : T.admissible W Z i) : C.loss T δ k t := by
  refine ⟨w.a,w.skip,w.real,w.near,w.cheap,?_⟩
  intro b u no
  rw [w.names]
  exact ⟨fun g => e.2 _ (w.future _ u no g),fun g => e.1 _ (w.past _ u no g)⟩

theorem skipped {δ k t : Nat} (h : C.loss T δ k t) :
    ∃ (a : Nat) (f : Nat → Option Nat), C.actual a ∧
    distance t (C.place a) (radius k*δ) ∧
    ∀ b, C.other δ k t a b → (¬∃ x, x<20 ∧ f x=some b) →
      (a<b → T.tests (C.goal a) (C.goal b).ahead) ∧
      (b<a → T.past (C.goal a) (C.goal b).back) := by
  obtain ⟨a,g,act,atPos,sm,e⟩ := h
  obtain ⟨l,b,ok⟩ := sm
  refine ⟨a,fun i => l[i]?,act,atPos,?_⟩
  intro y h no
  apply e _ h
  intro hit
  obtain ⟨i,w,rfl⟩ := List.mem_iff_getElem.mp (ok _ hit)
  exact no ⟨i,by omega,List.getElem?_eq_getElem w⟩

end Catalog

end
end GSH.Beacon
