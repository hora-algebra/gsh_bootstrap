import GSH.Reduction

/-!
An executable interface for deterministic finite automata. All data needed
for transitions and accepting tests is retained in the computational fields.
-/

set_option autoImplicit false
namespace GSH.Synthesis

structure DFA (A : Type) where
  Q : Type
  eq : DecidableEq Q
  enumerate : Unit → List Q
  complete : ∀ q, q ∈ enumerate ()
  step : Q → A → Q
  start : Q
  yes : Q → Bool

variable {A : Type}

namespace DFA

variable (D E : DFA A)

def states : List D.Q := D.enumerate ()
theorem full (q : D.Q) : q ∈ D.states := D.complete q

def machine : Machine A D.Q := ⟨D.step, D.start, fun q => D.yes q = true⟩
def run (w : Word A) : D.Q := D.machine.run w
def lang : Lang A := D.machine.lang

theorem regular : Regular D.lang := ⟨D.Q, D.machine, ⟨D.states, D.full⟩, rfl⟩

theorem run_snoc (w : Word A) (a : A) : D.run (w ++ [a]) = D.step (D.run w) a := by
  simp [run, Machine.run, machine, List.foldl_append]

theorem right_induction {P : Word A → Prop} (nil : P [])
    (snoc : ∀ w a, P w → P (w ++ [a])) (w : Word A) : P w := by
  rw [← List.reverse_reverse w]
  induction w.reverse with
  | nil => exact nil
  | cons a w ih => rw [List.reverse_cons]; exact snoc w.reverse a ih

def pair (f : Bool → Bool → Bool) : DFA A where
  Q := D.Q × E.Q
  eq := by
    letI := D.eq
    letI := E.eq
    exact inferInstance
  enumerate _ := D.states.flatMap (fun q => E.states.map (Prod.mk q))
  complete := by
    rintro ⟨q, r⟩
    exact List.mem_flatMap.mpr ⟨q, D.full _, List.mem_map.mpr ⟨r, E.full _, rfl⟩⟩
  step p a := (D.step p.1 a, E.step p.2 a)
  start := (D.start, E.start)
  yes p := f (D.yes p.1) (E.yes p.2)

theorem run_pair (f : Bool → Bool → Bool) (w : Word A) :
    (D.pair E f).run w = (D.run w, E.run w) := by
  induction w using right_induction with
  | nil => rfl
  | snoc w a ih => rw [run_snoc, ih, run_snoc, run_snoc]; rfl

theorem union_lang :
    (D.pair E (· || ·)).lang = either D.lang E.lang := by
  apply GSH.ext
  intro w
  change (D.pair E _).yes ((D.pair E _).run w) = true ↔ _
  rw [run_pair]
  exact Iff.of_eq (Bool.or_eq_true (D.yes (D.run w)) (E.yes (E.run w)))

def compl : DFA A := { D with yes := fun q => !(D.yes q) }

theorem compl_lang : D.compl.lang = neg D.lang := by
  apply GSH.ext
  intro w
  change (!D.yes (D.run w)) = true ↔ ¬ D.yes (D.run w) = true
  cases D.yes (D.run w) <;> decide

def empty : DFA A where
  Q := Unit
  eq := inferInstance
  enumerate _ := [()]
  complete := fun _ => List.mem_cons_self
  step := fun _ _ => ()
  start := ()
  yes := fun _ => false

def eps : DFA A where
  Q := Bool
  eq := inferInstance
  enumerate _ := [true, false]
  complete := fun q => by cases q <;> simp
  step := fun _ _ => false
  start := true
  yes := id

def atom [DecidableEq A] (a : A) : DFA A where
  Q := Option Bool
  eq := inferInstance
  enumerate _ := [none, some true, some false]
  complete := by
    rintro (_ | b)
    · simp
    · cases b <;> simp
  step q x := some ((q == none) && decide (x = a))
  start := none
  yes q := q == some true

theorem empty_lang : (empty : DFA A).lang = (fun _ => False) :=
  GSH.ext fun _ => by change false = true ↔ False; decide

theorem eps_lang : (eps : DFA A).lang = (fun w => w = []) := by
  apply GSH.ext
  intro w
  induction w using right_induction with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | snoc w a _ =>
    change eps.yes (eps.run (w ++ [a])) = true ↔ _
    rw [run_snoc]
    change false = true ↔ _
    simp

theorem atom_lang [DecidableEq A] (a : A) : (atom a).lang = (fun w => w = [a]) := by
  apply GSH.ext
  intro w
  induction w using right_induction with
  | nil => change false = true ↔ _; simp
  | snoc w b _ =>
    change (atom a).yes ((atom a).run (w ++ [b])) = true ↔ _
    rw [run_snoc]
    induction w using right_induction with
    | nil => simp [atom, run, Machine.run, machine]
    | snoc w c _ =>
      rw [run_snoc]
      change false = true ↔ _
      simp
      intro h
      have := congrArg List.length h
      simp at this

end DFA
end GSH.Synthesis
