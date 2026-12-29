import GSH.Decision.Minimum

/-!
Run with `lake build GSH.Decision.Minimum` and `lake env lean --run Examples.lean`.
The universal upper bound is only needed for the proof of optimality in
GSH.Solution, so this file can also run with a much smaller build.
-/

set_option autoImplicit false
open GSH
namespace Examples

def solve {A Q : Type} [DecidableEq Q] (alphabet : List A) (states : List Q)
    (step : Q → A → Q) (initial : Q) (final : Q → Bool) : Nat :=
  let dfa : Machine A Q := ⟨step,initial,fun q => final q=true⟩
  letI : DecidablePred dfa.accepts := fun q => decEq (final q) true
  Decision.height dfa alphabet states

def examples : List (String × Nat × Nat) :=
  let bit := [false,true]
  let eq0 : Fin 3 → Bool := fun q => decide (q=0)
  let toggle : Bool → Unit → Bool := fun q _ => !q
  let cycle : Fin 3 → Unit → Fin 3 := fun q _ => if q=0 then 0 else if q=1 then 2 else 1
  let group : Fin 3 → Bool → Fin 3 := fun q a =>
    if a then q+1 else if q=0 then 1 else if q=1 then 0 else 2
  [("Last letter is true",solve bit bit (fun _ a => a) false id,0),
   ("Unary even length",solve [()] bit toggle true id,1),
   ("All words with a redundant two-state cycle",solve [()] bit toggle true (fun _ => true),0),
   ("Unreachable two-state cycle",solve [()] [0,1,2] cycle 0 eq0,0),
   ("A 3-cycle and a transposition",solve bit [0,1,2] group 0 eq0,1),
   ("Empty alphabet",solve [] bit toggle true id,0),
   ("Repeated letters and states in the lists",solve [(),()] [false,true,true] toggle true id,1)]

end Examples

def main : IO Unit := do
  for (name,actual,expected) in Examples.examples do
    unless actual=expected do
      throw <| IO.userError s!"{name} returned {actual}, expected {expected}"
    IO.println s!"height {actual}    {name}"
