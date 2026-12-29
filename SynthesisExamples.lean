import GSH.Synthesis.Minimum

/-! Small executable checks of the synthesis algorithm. -/

set_option autoImplicit false
namespace GSH.Synthesis.Examples

private def display {A : Type} (atom : A → String) : Expr A → String
  | .empty => "∅"
  | .eps => "ε"
  | .atom a => atom a
  | .sum e f => "(" ++ display atom e ++ " + " ++ display atom f ++ ")"
  | .cat e f => "(" ++ display atom e ++ display atom f ++ ")"
  | .compl e => "¬" ++ display atom e
  | .star e => display atom e ++ "*"

private def evenLength : Machine Unit Bool where
  update q _ := !q
  start := true
  accepts q := q = true

private instance : DecidablePred evenLength.accepts :=
  fun q => inferInstanceAs (Decidable (q = true))

private theorem letters (a : Unit) : a ∈ [()] := by simp
private theorem states (q : Bool) : q ∈ [true, false] := by cases q <;> simp

private def parity := synthesize evenLength [()] [true, false] letters states

private def twice := normalize [()] letters (.star (.star (.atom ())))

private def doubleComplement :=
  normalize [true, false] states (.compl (.compl (.atom true)))

private def noLetters :=
  normalize ([] : List Empty) (by intro a; cases a) (.star .empty)

private def check {A : Type} (name : String) (atom : A → String) (e : Expr A)
    (expected : String) (height count : Nat) : IO Unit := do
  let result := display atom e
  if result == expected && e.height == height && operators e == count then
    IO.println s!"{name} gives {result}, height {height}, operators {count}"
  else
    throw (IO.userError s!"Unexpected result {result}, height {e.height}, operators {operators e}")

def run : IO Unit := do
  check "Even length" (fun _ => "a") parity.val "(aa)*" 1 2
  check "Nested unary stars" (fun _ => "a") twice.val "¬∅" 0 1
  check "Double complement" (fun b => if b then "b" else "a") doubleComplement.val "b" 0 0
  check "Empty alphabet" (fun x => nomatch x) noLetters.val "ε" 0 0

end GSH.Synthesis.Examples

def main : IO Unit := GSH.Synthesis.Examples.run
