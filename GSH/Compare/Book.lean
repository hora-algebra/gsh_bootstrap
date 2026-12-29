module

public import GSH.Compare.Conflict

@[expose] public section

/-!
Each primary determines one letter. Its concrete copy can now
have a private pair of digits and a private scalar address.
Use the same exclusion group in both tests against unequal
high copies. This avoids the choice of a negative witness
for the right-hand signature.
-/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

open LowPulse

inductive Slot (D E G T : Type)
| base (r : Recipe D E G)
| west (t : T)
| east (t : T)
| home | flip | void

theorem slots (hd : Listed D) (he : Listed E) (hg : Listed G)
    (ht : Listed T) : Listed (Slot D E G T) := by
  let f : Slot D E G T → Recipe D E G ⊕ T ⊕ T ⊕ Fin 3
    | .base r => .inl r
    | .west t => .inr (.inl t)
    | .east t => .inr (.inr (.inl t))
    | .home => .inr (.inr (.inr 0))
    | .flip => .inr (.inr (.inr 1))
    | .void => .inr (.inr (.inr 2))
  exact Stages.listed_inj ((recipes hd he hg).sumType
    (ht.sumType (ht.sumType (Listed.fin 3)))) f
    (by intro x y;cases x <;> cases y <;> simp [f])

abbrev Word (D E G T : Type) := Slot D E G T → Int
abbrev Report (D E G : Type) := Option (Letter D E G × Letter D E G)

def exclude : Report D E G → Option G
| some (.inr _, .inr g) => some g
| _ => none

def group : Letter D E G → Option G
| .inl _ => none
| .inr g => some g

def reserved (u : Letter D E G) (r : Report D E G) :=
  ∀ g, group u=some g → exclude r≠some g

def first (x : Word D E G T) : Vector D E G := fun i => x (.base i)

def checked : Slot D E G T → Prop
| .base r => r.2.tested
| .west _ | .home => True
| _ => False

def permitted : Slot D E G T → Int → Prop
| .base r => r.2.permit
| .west _ => I
| .home => fun v => v=0
| _ => fun _ => True

theorem permitted.zero (s : Slot D E G T) : permitted s 0 := by
  cases s with
  | base r => exact r.2.zero
  | west t => exact inner
  | home => rfl
  | east | flip | void => trivial

structure Book (D E G T : Type) where
  tag : T → Letter D E G
  adr : Address T

namespace Book
variable (a : Book D E G T)

def radix : Slot D E G T → Int
| .base _ | .west _ | .east _ => B
| .home | .flip | .void => a.adr.B

theorem large (s : Slot D E G T) : 1000000≤a.radix s := by
  cases s <;> first | exact a.adr.room | exact (by decide : 1000000≤B)

def west (t v : T) : Sides B :=
  match a.tag t with
  | .inl _ => Sides.left one_ok
  | .inr _ => if t=v then triple else defaultL

def east (t v : T) : Sides B :=
  match a.tag t with
  | .inl _ => Sides.right far_ok
  | .inr _ => if t=v then defaultR else defaultL

def home (t : T) : Sides a.adr.B :=
  match a.tag t with
  | .inl _ => Sides.left (a.adr.bound t)
  | .inr _ => Sides.left (a.adr.safe none)

def flip (t : T) : Sides a.adr.B :=
  match a.tag t with
  | .inl _ => Sides.right (a.adr.bound t)
  | .inr _ => Sides.left (a.adr.safe none)

def void (t : T) : Sides a.adr.B :=
  match a.tag t with
  | .inl _ => Sides.left (a.adr.bound t)
  | .inr _ => Sides.right (a.adr.safe none)

def rule (t : T) : (s : Slot D E G T) → Sides (a.radix s)
| .base r => pair r (a.tag t)
| .west j => a.west t j
| .east j => a.east t j
| .home => a.home t
| .flip => a.flip t
| .void => a.void t

def L (t : T) (x : Word D E G T) := ∀ s, (a.rule t s).L (x s)
def Q (t : T) (y : Word D E G T) := ∀ s, (a.rule t s).R (y s)
def freeL (t : T) (x : Word D E G T) :=
  group (a.tag t)=none → ¬a.adr.banned t (x .flip)
def freeR (t : T) (y : Word D E G T) :=
  group (a.tag t)=none → ¬a.adr.banned t (y .home) ∧ ¬a.adr.banned t (y .void)

def near (x y z : Word D E G T) := ∀ s, Close (a.radix s) 2 (x s+y s) (z s)

def passes (y : Word D E G T) (r : Int) :=
  ∀ s, checked s → ∃ v, permitted s v ∧ Close (a.radix s) r v (y s)
end Book
end
end GSH.Compare

