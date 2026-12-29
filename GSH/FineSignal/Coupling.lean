module

public import GSH.FineSignal.Active
public import GSH.Coarse.Unique

@[expose] public section

/-!
Two-scale physical arms with one choice of tag at each scale.
Coarse tags point to a fine plan via their reported full labels.
The eligibility test uses only a coarse tag. Its content about an
actual scalar is recovered on any coarse agreement.
-/
set_option autoImplicit false
namespace GSH.FineSignal
open Coarse Stages Multiple
variable {L H : Type} {r δ : Int} {m d s k c : Nat}
variable {E : Fin s → Type} {U : Demand s}

structure Coupling (G : Dispatch E U δ k c) (S : Scale L H m r) (d : Nat) where
  A : Place G
  plan : Alphabet E k → S.Plan d
  extension : A.T → Bool
  pos : 0<d
  room : r+5≤narrow δ

namespace Coupling
variable {G : Dispatch E U δ k c} {S : Scale L H m r}
variable (P : Coupling G S d)
abbrev T := P.A.T
noncomputable def D (_ : Coupling G S d) := S.stride d
noncomputable def N := P.D*P.A.W.N

theorem dp : 0<P.D := S.size P.pos
theorem np : 0<P.N := Int.mul_pos P.dp P.A.W.positive

noncomputable def project (q : Pair E k) : S.View × S.View :=
  (S.view (P.plan q.1),S.view (P.plan q.2))

def target (t : P.T) := P.plan (P.A.label t)

def admissible (t : P.T) :=
  match P.target t with
  | .inl (l,_,_) => ¬S.blocked P.project (G.proposed t true) l
  | .inr _ => True

structure Arm (P : Coupling G S d) where
  t : P.T
  e : Option S.T
  g : Int
  a : Int
  α : Int

def Together (x y : P.Arm) := x.t=y.t ∧ x.e=y.e
noncomputable def physical (x : P.Arm) := x.α+P.D*x.a

def left (x : P.Arm) :=
  P.A.L x.t x.g x.a ∧ S.preL (P.target x.t) x.e x.α ∧ P.admissible x.t

def right (y : P.Arm) :=
  P.A.R y.t y.g y.a ∧ S.preR (P.target y.t) y.e y.α ∧ P.admissible y.t

def extreme (x y : P.Arm) := x.a+y.a=0 ∧ x.α+y.α=P.D-1

def Lhs (x : P.Arm) :=
  P.left x ∧ (P.extension x.t=true → ∃ y, P.right y ∧ P.Together x y ∧ P.extreme x y)

def Rhs (y : P.Arm) :=
  P.right y ∧ (P.extension y.t=true → ∃ x, P.left x ∧ P.Together x y ∧ P.extreme x y)

def picked (z v : Int) (l : L) :=
  S.signal v l ∧ ¬S.blocked P.project (P.A.lists z false) l

def original (z v : Int) := ∀ l, ¬P.picked z v l

theorem unique {l l' : L} {z v : Int} (first : P.picked z v l) (other : P.picked z v l') :
    l=l' := Scheme.unique _ first.1 other.1

end Coupling
end GSH.FineSignal
