import GSH.Synthesis.Machine

/-!
After a subset construction, replace reachable states by indices. This
prevents repeated evaluation of the earlier set-valued transitions.
-/

set_option autoImplicit false
namespace GSH.Synthesis.DFA

variable {A B : Type}

private def slot [DecidableEq B] (xs : List B) (b : B) (h : b ∈ xs) : Fin xs.length :=
  ⟨xs.idxOf b, List.idxOf_lt_length_of_mem h⟩

private theorem slot_eq [DecidableEq B] (xs : List B) (b : B) (h : b ∈ xs) :
    xs[(slot xs b h).val] = b := by
  have e : xs[xs.idxOf b]? = some b := by
    induction xs with
    | nil => simp at h
    | cons a xs ih =>
      by_cases eq : a = b
      · simp [eq]
      · have ne : (a == b) = false := by simp [eq]
        simp [List.idxOf_cons, ne, ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))]
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h)] at e
  exact Option.some.inj e

private theorem covered {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  have e : (List.finRange n)[i.val] = i := by
    rw [List.getElem_finRange]
    rfl
  exact e ▸ List.getElem_mem h

variable (D : DFA A)

private abbrev Number := Fin D.states.length

private def readState (i : D.Number) : D.Q := D.states[i.val]

private def encode (q : D.Q) : D.Number :=
  letI := D.eq
  slot D.states q (D.full q)

private theorem encode_read (q : D.Q) : D.readState (D.encode q) = q := by
  letI := D.eq
  exact slot_eq D.states q (D.full q)

variable [DecidableEq A] (letters : List A) (ha : ∀ a, a ∈ letters)

private def transitions : Vector (Vector D.Number letters.length) D.states.length :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    D.encode (D.step (D.readState i) letters[j.val])

private def flags : Vector Bool D.states.length :=
  Vector.ofFn fun i => D.yes (D.readState i)

def indexed : DFA A :=
  let t := D.transitions letters
  let f := D.flags
  { Q := D.Number
    eq := inferInstance
    enumerate := fun _ => List.finRange _
    complete := covered
    step := fun i a => t[i.val][(slot letters a (ha a)).val]
    start := D.encode D.start
    yes := fun i => f[i.val] }

private theorem step_indexed (i : D.Number) (a : A) :
    D.readState ((D.indexed letters ha).step i a) = D.step (D.readState i) a := by
  change D.readState (D.transitions letters)[i.val][(slot letters a (ha a)).val] = _
  simp only [transitions, Vector.getElem_ofFn, encode_read]
  rw [slot_eq]

private theorem run_indexed (w : Word A) :
    D.readState ((D.indexed letters ha).run w) = D.run w := by
  induction w using right_induction with
  | nil => exact D.encode_read D.start
  | snoc w a ih => rw [run_snoc, D.step_indexed, ih, D.run_snoc]

theorem indexed_lang : (D.indexed letters ha).lang = D.lang := by
  apply GSH.ext
  intro w
  let i : D.Number := (D.indexed letters ha).run w
  change D.flags[i.val] = true ↔ D.yes (D.run w) = true
  simp only [flags, Vector.getElem_ofFn]
  rw [← D.run_indexed letters ha w]
  rfl

end GSH.Synthesis.DFA
