import GSH.Synthesis.Machine

/-!
A finite list of subsets, with equality and image computed using a known
enumeration of the carrier.
-/

set_option autoImplicit false
namespace GSH.Synthesis

variable {A B : Type}

private def write [DecidableEq B] (x : B) (b : Bool) (f : B → Bool) (y : B) :=
  if y = x then b else f y

def masks [DecidableEq B] : List B → List (B → Bool)
  | [] => [fun _ => false]
  | x :: l => (masks l).map (write x false) ++ (masks l).map (write x true)

private theorem covers [DecidableEq B] (f : B → Bool) (l : List B) :
    ∃ g ∈ masks l, ∀ x ∈ l, g x = f x := by
  induction l with
  | nil => exact ⟨_, List.mem_cons_self, by simp⟩
  | cons x l ih =>
    obtain ⟨g, h, eq⟩ := ih
    refine ⟨write x (f x) g, ?_, ?_⟩
    · rw [masks, List.mem_append]
      cases f x with
      | false => exact .inl (List.mem_map_of_mem h)
      | true => exact .inr (List.mem_map_of_mem h)
    · intro y mem
      by_cases e : y = x
      · simp [write, e]
      exact (if_neg e).trans (eq y ((List.mem_cons.mp mem).resolve_left e))

theorem masks_full [DecidableEq B] {l : List B} (all : ∀ x, x ∈ l) (f : B → Bool) :
    f ∈ masks l := by
  obtain ⟨g, h, eq⟩ := covers f l
  exact (show g = f from funext fun x => eq _ (all x)) ▸ h

def maskEq (l : List B) (all : ∀ x, x ∈ l) : DecidableEq (B → Bool) := fun f g =>
  if e : (l.all fun x => decide (f x = g x)) = true then
    isTrue (funext fun x => of_decide_eq_true ((List.all_eq_true.mp e) x (all x)))
  else isFalse (by
    intro h
    apply e
    exact List.all_eq_true.mpr (fun x _ => decide_eq_true (congrFun h x)))

namespace DFA

variable (D : DFA A)

abbrev Mask := D.Q → Bool

def push (s : D.Mask) (a : A) (r : D.Q) : Bool :=
  letI := D.eq
  D.states.any (fun q => s q && decide (D.step q a = r))

theorem push_iff (s : D.Mask) (a : A) (r : D.Q) :
    D.push s a r = true ↔ ∃ q, s q = true ∧ D.step q a = r := by
  simp [push, D.full]

def test (s : D.Mask) : Bool := D.states.any (fun q => s q && D.yes q)

theorem test_iff (s : D.Mask) :
    D.test s = true ↔ ∃ q, s q = true ∧ D.yes q = true := by
  simp [test, D.full]

def add (s : D.Mask) (flag : Bool) (q : D.Q) : Bool :=
  letI := D.eq
  s q || (flag && decide (q = D.start))

theorem add_iff (s : D.Mask) (flag : Bool) (q : D.Q) :
    D.add s flag q = true ↔ s q = true ∨ flag = true ∧ q = D.start := by
  simp [add]

end DFA
end GSH.Synthesis
