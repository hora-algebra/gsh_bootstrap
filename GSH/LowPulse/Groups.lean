module

public import GSH.LowPulse.Main

@[expose] public section

/-!
Labels, groups and colors of the supplementary test. The
first-stage payment may instead be a low label; those tags
have no group and produce zero on every supplementary left.
-/
set_option autoImplicit false
namespace GSH.LowPulse
open Stages Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {h : Common E δ k}
    {i : Fin s} {D : Type} {d : Domain s δ} {p : Part}

open Signals
structure Keys {E : Fin 2 → Type} {D : Demand 2} {k c : Nat} {δ : Int}
    (a : Ready E D δ k c) (H G C : Type) where
  high : E 0 → Option H
  group : H → G
  color : H → C
  groups : Listed G
  all : Listed C
  pal : Palette C 2000

namespace Keys
variable {E : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} (p : Keys a H G C)

noncomputable section
open Classical

def target (t : a.A) := p.high (a.R.label 0 t).1

def role (t : a.T) : Option H :=
  if e : t.1=0 then p.target (cast (congrArg (fun i => (a.P i).T) e) t.2) else none

theorem active (t : a.A) : p.role (a.onA t)=p.target t := by
  simp [role,Ready.onA] <;> rfl

theorem passive (t : a.F) : p.role (a.onF t)=none := by
  simp [role,Ready.onF]

def matchTag (b : Answer (Full E k 0)) : Option H :=
  match b with
  | some (i,j) => if p.high i.1=p.high j.1 then p.high i.1 else none
  | none => none

def announce (t : a.A) := p.matchTag (a.announce t)
def guess (z : a.V) := p.matchTag (a.parse z)
def orient (_ : Keys a H G C) (t : a.T) (j : a.Z) :=
  if e : t.1=0 then a.bits (cast (congrArg (fun i => (a.P i).T) e) t.2) j else false

theorem first (t : a.A) (j : a.Z) :
    p.orient (a.onA t) j=a.bits t j := by
  simp [orient,Ready.onA] <;> rfl

abbrev I (_ : Keys a H G C) := G × a.Z
abbrev X (p : Keys a H G C) := Vec p.I

theorem listed : Listed p.I := p.groups.prod (Listed.fin _)
theorem zero : Digit p.pal.B 0 := ⟨Int.le_refl _,p.pal.pos⟩

def slot (t : a.T) (i : p.I) : Sides p.pal.B :=
  match p.role t with
  | none => Sides.left p.zero
  | some h =>
      if i.1=p.group h ∧ p.orient t i.2 then
        Sides.right (p.pal.digit (p.color h)) else Sides.left p.zero

def left (t : a.T) (x : p.X) := ∀ i, (p.slot t i).L (x i)
def right (t : a.T) (y : p.X) := ∀ i, (p.slot t i).R (y i)

theorem full (t : a.T) (z : p.X) (ok : ∀ i, Digit p.pal.B (z i)) :
    ∃ x y, p.left t x ∧ p.right t y ∧ valSum x y=z := by
  have all (i : p.I) := (p.slot t i).full (ok i)
  exact ⟨fun i => (all i).choose,fun i => (all i).choose_spec.choose,
    fun i => (all i).choose_spec.choose_spec.1,
    fun i => (all i).choose_spec.choose_spec.2.1,
    funext fun i => (all i).choose_spec.choose_spec.2.2⟩

end
end Keys
end GSH.LowPulse

