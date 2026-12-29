module

public import GSH.Mixed.Placement
public import GSH.Mixed.Census
public import GSH.Mixed.Engine
public import GSH.Factors

@[expose] public section

/-!
One-sided public predicates. L and R are possible physical arms,
including all their fields, witnesses and auxiliary claims.
Neither a left witness nor a right witness sees the other factor.
The same receiver is used in the outgoing and incoming computations
within an ordinary factor.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

inductive Hand where
  | low
  | high
  deriving DecidableEq, Repr

def Region.hand : Region → Hand
  | .low _ => .low
  | .high _ => .high

/-- The Bool in the receiver test says that the right endpoint is
the actual end of the word. Its false branch must not rely on such
a claim. A left application includes its own incoming receipt, if
any, and can check compatibility of both ends of the factor. -/
structure Tests (α V L R : Type) where
  leaving : L → Hand
  coming : R → Hand
  left : V ⊕ R → L → Lang α
  right : R → Bool → Lang α

/-- A physical interpretation at a true beginning or at a receiver.
The actual semantic suffix is used, including all later pads. -/
structure Reading (α S K V R : Type) where
  root : Word α → Cursor K S
  birth : R → Word α → Mark K S V

namespace Reading
variable {α S K V R : Type} (D : Reading α S K V R)
def start : V ⊕ R → Word α → Mark K S V
  | .inl x, w => (D.root w).atValue x
  | .inr r, w => D.birth r w
end Reading

variable {α I K S M V L R : Type} {g : RawScale} {A : Raw α g}
  {D : Reading α S K V R} {E : Engine I K S M V} {T : Action α M V}
  {J : Tests α V L R}
  {i : V ⊕ R} {u w z : Word α} {l : L} {r : R}
  {x y : V} {c p q : Nat} {a : Region}

namespace Tests
variable (J) (g) (A) (D) (E) (T)

def incoming : V ⊕ R → Bool → Lang α
  | .inl _, _, _ => True
  | .inr r, atEnd, w => J.right r atEnd w

def sends (i : V ⊕ R) (w : Word α) :=
  0<w.length ∧ w.length≤g.limit ∧ J.incoming i false w ∧ ∃ l, J.left i l w

def value (D : Reading α S K V R) (E : Engine I K S M V) (T : Action α M V)
    (i : V ⊕ R) (w : Word α) :=
  E.answer T (D.start i w)

def last (i : V ⊕ R) (y : V) (w : Word α) :=
  (0<w.length ∨ ∃ x, i=.inl x) ∧ w.length≤g.limit ∧ J.incoming i true w ∧
    value D E T i w=y

def system : System α V R where
  send := J.sends g
  finish := J.last g D E T
  pad := A.pad
  value := value D E T

theorem bounded : (J.system g A D E T).Bounded g.limit where
  send := fun _ _ ok => ok.2.1
  finish := fun _ _ _ ok => ok.2.1
  pad := fun _ ok => (A.pad_bound ok).2

/-- An interior receiving test sees only a prefix of the remaining
raw word. There is no bound on the remainder and no promise from
its sender that any of its claims are accurate. -/
def received (r : R) (w : Word α) : Prop :=
  0<w.length ∧ (J.right r true w ∨
    ∃ u v, w=u++v ∧ 0<u.length ∧ J.right r false u)

variable {J g A D E T}

theorem interpret (start : (J.system g A D E T).begins r w) : J.received r w := by
  rcases start with ⟨y,⟨pos,_,ok,_⟩⟩|⟨u,v,⟨pos,_,ok,_⟩,rfl⟩
  · rcases pos with pos|⟨x,eq⟩
    · exact ⟨pos,Or.inl ok⟩
    · contradiction
  · exact ⟨by rw [List.length_append]; omega,Or.inr ⟨u,v,rfl,pos,ok⟩⟩

end Tests
end
end GSH.Mixed
