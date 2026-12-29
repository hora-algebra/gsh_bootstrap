import Minimum

/-! Executable tests of the Mathlib / OpenAI interface. -/
set_option autoImplicit false
open OAI.GeneralizedStarHeight
open ExactHeight

namespace HeightExamples

def showExpr {A : Type} (label : A → String) : Expression A → String
  | .zero => "∅"
  | .one => "ε"
  | .letter a => label a
  | .union x y => "(" ++ showExpr label x ++ " + " ++ showExpr label y ++ ")"
  | .concat x y => "(" ++ showExpr label x ++ " · " ++ showExpr label y ++ ")"
  | .compl x => "¬" ++ showExpr label x
  | .star x => "(" ++ showExpr label x ++ ")*"

def check {A : Type} [DecidableEq A] (title : String) (expected cost : Nat)
    (letters : List A) (all : ∀ a, a ∈ letters) (label : A → String)
    (step : Bool → A → Bool) (start : Bool) (accept : Bool → Bool) : IO Unit :=
  let D : DFA A Bool := ⟨step,start,{q | accept q = true}⟩
  letI : DecidablePred (fun q => q ∈ D.accept) := fun q =>
    inferInstanceAs (Decidable (accept q = true))
  let states := [false,true]
  let h := minimum D letters states
  let out := (expression D letters states all (by intro q; cases q <;> simp [states])).val
  if h = expected ∧ out.height = h ∧ operators out = cost then
    IO.println s!"{title}. Height {h}, {operators out} operators. {showExpr label out}"
  else
    throw <| IO.userError s!"{title} failed"

def run : IO Unit := do
  let step : Bool → Unit → Bool := fun q _ => !q
  check "Even unary length" 1 2 [()] (by intro a; cases a; simp) (fun _ => "a") step true id
  check "All words with an invisible state cycle" 0 1 [()] (by intro a; cases a; simp)
    (fun _ => "a") step true (fun _ => true)
  check "Binary words ending in b" 0 2 [false,true] (by intro a; cases a <;> simp)
    (fun x => if x then "b" else "a") (fun _ a => a) false id
  check "Empty alphabet" 0 0 ([] : List Empty) (by intro a; cases a)
    Empty.elim (fun _ x => x.elim) true id

end HeightExamples

def main := HeightExamples.run
