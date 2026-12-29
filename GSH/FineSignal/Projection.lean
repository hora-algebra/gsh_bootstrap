module

public import GSH.FineSignal.Realize

@[expose] public section

/-!
The auxiliary projection of an active primary stores a canonical
fine residue. This single residue supplies both the proposed
self-pair with its layer tests and all foreign indication lists.
On a passive primary the projection just holds two residues.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scale
open Ordinary Pack
variable {L H : Type} {r : Int} {m : Nat}
variable (S : Scale L H m r)
abbrev Pin := Fin S.N.toNat
abbrev View := (L × S.Pin) ⊕ (S.Pin × S.Pin)

theorem finite : Listed S.View :=
  (S.A.all.prod (Listed.fin _)).sumType ((Listed.fin _).prod (Listed.fin _))

noncomputable def pin (a : Int) : S.Pin :=
  ⟨(a%S.N).toNat,by obtain ⟨_,_⟩ := rem S.np a;omega⟩

theorem pinned (a : Int) : ((S.pin a).val:Int)=a%S.N := by
  have h := (rem S.np a).1
  exact Int.toNat_of_nonneg h

noncomputable def read (p : S.Pin) := S.decode (p.val:Int)

theorem readPin (a : Int) : S.read (S.pin a)=S.decode a := by
  rw [read,pinned,periodic]

def Left (p : S.View) (e : Option S.T) (a : Int) : Prop :=
  match p, e with
  | .inl (l,k), some t =>
    S.A.label t=l ∧ ∃ x, S.Lhs t x ∧ a%S.N=S.left t x%S.N ∧
      S.A.leftChecks t x (S.A.preliminary (S.read k)) (S.A.matching (S.read k))
  | .inr (i,_), none => i=S.pin a
  | _, _ => False

def Right (p : S.View) (e : Option S.T) (b : Int) : Prop :=
  match p, e with
  | .inl (l,k), some t =>
    S.A.label t=l ∧ ∃ y u v, S.Rhs t y u v ∧ b%S.N=S.right t y u v%S.N ∧
      S.A.rightChecks t y (S.A.preliminary (S.read k)) (S.A.matching (S.read k)) ∧
      ∀ g, g≠S.A.owner l →
        S.A.hits true (S.A.extra y) g true=S.A.hits true (S.A.extra (S.read k)) g true
  | .inr (_,j), none => j=S.pin b
  | _, _ => False

def special (p : S.View) (g : H) : Prop :=
  match p with
  | .inl (l,_) => S.A.owner l=g
  | .inr _ => False

theorem atMost (p : S.View) : Mix.Small (S.special p) 1 := by
  cases p with
  | inl x => exact Mix.Small.unique fun _ _ h k => Eq.trans (Eq.symm h) k
  | inr x => exact Mix.Small.empty fun _ h => h

def test (p q : S.View) (g : H) (l : L) : Prop :=
  match p,q with
  | .inl _, .inl (_,y) => S.A.hits true (S.A.extra (S.read y)) g true l
  | .inl _, .inr (_,y) => S.A.hits true (S.A.extra (S.read y)) g true l
  | .inr (x,_), .inl _ => S.A.hits true (S.A.extra (S.read x)) g false l
  | .inr (x,_), .inr (_,y) =>
    S.A.hits true (S.A.extra (S.decode ((x.val:Int)+y.val))) g true l

def forbid (p q : S.View) (l : L) :=
  S.special p (S.A.owner l) ∨ S.special q (S.A.owner l) ∨ S.test p q (S.A.owner l) l

theorem four (p q : S.View) (g : H) : Mix.Small (S.test p q g) 4 := by
  cases p <;> cases q <;> exact S.A.four _ _ _ _

def signal (z : Int) (l : L) := S.A.signal (S.decode z) l
def admissible (z : Int) (l : L) :=
  ∀ a, S.A.preliminary (S.decode z)=some (a,a) → S.A.owner a≠S.A.owner l

end GSH.FineSignal.Scale
