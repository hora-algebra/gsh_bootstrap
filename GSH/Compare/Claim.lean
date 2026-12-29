module

public import GSH.Compare.Card

@[expose] public section

/-!
Unilateral tests by quantification over the opposite mask.
No information about the actual opposing piece is used.
-/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

namespace Book
variable {a : Book D E G T} {x y z : Word D E G T} {r : Report D E G}

open Pack

def watchL (a : Book D E G T) (i : T) (r : Report D E G) (z : Word D E G T)
    (c : Card D E G) :=
  match a.tag i with
  | .inl _ => (a.flag r z).east=c.flags.east ∧
              (a.flag r z).someR=c.flags.someR ∧ roofL a z=c.topLeft
  | .inr _ => (a.flag r z).noneR=c.flags.noneR

def watchR (a : Book D E G T) (i : T) (r : Report D E G) (z : Word D E G T)
    (c : Card D E G) :=
  (a.flag r z).west=c.flags.west ∧
  (a.flag r z).someL=c.flags.someL ∧
  (a.flag r z).noneL=c.flags.noneL ∧
  match a.tag i with
  | .inl _ => (a.flag r z).noneR=c.flags.noneR ∧ roofR a z=c.topRight
  | .inr _ => (a.flag r z).east=c.flags.east ∧ (a.flag r z).someR=c.flags.someR

def acceptsL (a : Book D E G T) (t : T) (c : Card D E G)
    (r : Report D E G) (x : Word D E G T) :=
  (∀ v, first x v=(c.left v).val) ∧
  ∀ y, a.Q t y → a.watchL t r (valSum x y) c

def acceptsR (a : Book D E G T) (t : T) (c : Card D E G)
    (r : Report D E G) (y : Word D E G T) :=
  (∀ v, first y v=(c.right v).val) ∧
  ∀ x, a.L t x → a.watchR t r (valSum x y) c

variable {c : Card D E G}

structure Verified (a : Book D E G T) (u : Letter D E G) (r : Report D E G)
    (z : Word D E G T) (c : Card D E G) : Prop where
  primary : first z=c.total
  truth : a.flag r z=c.flags
  edge : group u=none → (roof a z ↔ fullCard c)

theorem Verified.status {u : Letter D E G} (v : a.Verified u r z c) :
    a.read r z=c.read r := by rw [read,v.primary,v.truth];rfl

theorem Flags.eq {f g : Flags} (a : f.west=g.west) (b : f.east=g.east)
    (c : f.someL=g.someL) (d : f.noneL=g.noneL) (e : f.someR=g.someR)
    (v : f.noneR=g.noneR) : f=g := by
  cases f;cases g;simp_all

theorem verified (l : a.L i x) (w : a.Q i y)
    (u : a.acceptsL i c r x) (v : a.acceptsR i c r y) :
    a.Verified (a.tag i) r (valSum x y) c := by
  have sum : first (valSum x y)=c.total := by
    funext h
    change first x h+first y h=(c.left h).val+(c.right h).val
    rw [u.1,v.1]
  have left := u.2 y w
  obtain ⟨ww,sl,nl,rt⟩ := v.2 x l
  unfold watchL at left
  cases h : a.tag i with
  | inl b =>
    rw [h] at left rt
    obtain ⟨x₁,x₂,x₃⟩ := left
    obtain ⟨y₁,y₂⟩ := rt
    refine ⟨sum,Flags.eq ww x₁ sl nl x₂ y₁,?_⟩
    intro _
    rw [top,sum,x₃,y₂];rfl
  | inr b =>
    rw [h] at left rt
    obtain ⟨y₁,y₂⟩ := rt
    exact ⟨sum,Flags.eq ww y₁ sl nl y₂ left,by simp [group]⟩
end Book
end
end GSH.Compare

