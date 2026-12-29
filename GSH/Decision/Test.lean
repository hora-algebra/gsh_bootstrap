module

public import GSH.Decision.Powers
public import GSH.Decision.Closure

@[expose] public section

set_option autoImplicit false
namespace GSH.Decision
variable {A Q : Type} {states : List Q} {alphabet : List A}
  {C : Machine A Q} {f g : Q → Q} {m n i j : Nat}

section
variable (C : Machine A Q) [DecidablePred C.accepts]

def checkTriple (n : Nat) (u v w : Q → Q) : Bool :=
  decide (C.accepts (w (Nat.repeat v n (u C.start))) ↔
    C.accepts (w (Nat.repeat v (n+1) (u C.start))))

theorem triple_iff (n : Nat) (u v w : Q → Q) :
    checkTriple C n u v w=true ↔ agrees C n u v w :=
  decide_eq_true_iff

variable [DecidableEq Q]

/-- The alphabet and state lists must be exhaustive. Repetition in either
list is harmless. No minimality or reachability requirement is imposed. -/
def test (alphabet : List A) (states : List Q) : Bool :=
  let fs := transitions C alphabet states
  fs.all fun v => fs.all fun u => fs.all fun w => checkTriple C states.length u v w

def height (alphabet : List A) (states : List Q) : Nat :=
  if test C alphabet states then 0 else 1

theorem test_iff (ha : ∀ a, a ∈ alphabet) (hq : ∀ q, q ∈ states) :
    test C alphabet states=true ↔
      ∀ x y z : Word A, agrees C states.length (move C x) (move C y) (move C z) := by
  simp only [test,List.all_eq_true,triple_iff,transitions_iff hq ha]
  constructor
  · exact fun h x y z => h _ ⟨y,rfl⟩ _ ⟨x,rfl⟩ _ ⟨z,rfl⟩
  · rintro h _ ⟨y,rfl⟩ _ ⟨x,rfl⟩ _ ⟨z,rfl⟩
    exact h x y z

end

end GSH.Decision
