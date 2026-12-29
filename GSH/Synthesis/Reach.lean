import GSH.Synthesis.Machine
import GSH.Counting

/-!
Explore the states reachable from the start. The list of all states supplies
only a termination proof. The program never needs to enumerate the full
subset automaton to find its reachable part.
-/

set_option autoImplicit false
namespace GSH.Synthesis.DFA

variable {A : Type} (D : DFA A) (letters : List A)

private def next (seen : List D.Q) : List D.Q :=
  seen.flatMap (fun q => letters.map (D.step q))

private def fresh (seen : List D.Q) (q : D.Q) : Bool :=
  letI := D.eq
  decide (q ∉ seen)

private theorem fresh_iff (seen : List D.Q) (q : D.Q) :
    D.fresh seen q = true ↔ q ∉ seen := by
  simp [fresh]

private structure Seen (seen : List D.Q) : Prop where
  init : D.start ∈ seen
  paths : ∀ q ∈ seen, ∃ w, D.run w = q
  unique : seen.Nodup

private theorem more {seen : List D.Q} (h : D.Seen seen) {r : D.Q}
    (e : (D.next letters seen).find? (D.fresh seen) = some r) : D.Seen (r :: seen) := by
  have ne := (D.fresh_iff _ _).mp (List.find?_some e)
  refine ⟨.tail _ h.init, ?_, List.nodup_cons.mpr ⟨ne, h.unique⟩⟩
  intro q mem
  rcases List.mem_cons.mp mem with rfl | old
  · obtain ⟨p, hp, step⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some e)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp step
    obtain ⟨w, rfl⟩ := h.paths p hp
    exact ⟨_, D.run_snoc w a⟩
  · exact h.paths q old

private theorem done (ha : ∀ a, a ∈ letters) {seen : List D.Q} (h : D.Seen seen)
    (e : (D.next letters seen).find? (D.fresh seen) = none) :
    ∀ q, q ∈ seen ↔ ∃ w, D.run w = q := by
  intro q
  refine ⟨h.paths q, ?_⟩
  rintro ⟨w, rfl⟩
  induction w using right_induction with
  | nil => exact h.init
  | snoc w a ih =>
    rw [D.run_snoc]
    have target : D.step (D.run w) a ∈ D.next letters seen :=
      List.mem_flatMap.mpr ⟨_, ih, List.mem_map_of_mem (ha a)⟩
    exact Classical.byContradiction fun out =>
      List.find?_eq_none.mp e _ target ((D.fresh_iff _ _).mpr out)

private def explore (ha : ∀ a, a ∈ letters) (seen : List D.Q) (h : D.Seen seen) :
    {t : List D.Q // ∀ q, q ∈ t ↔ ∃ w, D.run w = q} :=
  match e : (D.next letters seen).find? (D.fresh seen) with
  | none => ⟨seen, D.done letters ha h e⟩
  | some r => explore ha (r :: seen) (D.more letters h e)
termination_by D.states.length - seen.length
decreasing_by
  have room := Count.nodup_le (l := D.states) (D.more letters h e).unique
    (fun q _ => D.full q)
  simp only [List.length_cons] at room ⊢
  omega

def reachable (ha : ∀ a, a ∈ letters) :
    {t : List D.Q // ∀ q, q ∈ t ↔ ∃ w, D.run w = q} :=
  D.explore letters ha [D.start] ⟨List.mem_cons_self,
    fun q h => ⟨[], (List.mem_singleton.mp h).symm⟩, by simp⟩

def trim (ha : ∀ a, a ∈ letters) : DFA A :=
  let t := D.reachable letters ha
  { Q := {q : D.Q // q ∈ t.val}
    eq := by
      letI := D.eq
      exact inferInstance
    enumerate := fun _ => t.val.attach
    complete := List.mem_attach _
    step := fun q a => ⟨D.step q.val a, by
      obtain ⟨w, e⟩ := (t.property q.val).mp q.property
      exact (t.property _).mpr ⟨w ++ [a], by rw [D.run_snoc, e]⟩⟩
    start := ⟨D.start, (t.property _).mpr ⟨[], rfl⟩⟩
    yes := fun q => D.yes q.val }

theorem trim_run (ha : ∀ a, a ∈ letters) (w : Word A) :
    ((D.trim letters ha).run w).val = D.run w := by
  induction w using right_induction with
  | nil => rfl
  | snoc w a ih =>
    rw [run_snoc, run_snoc]
    exact congrArg (fun x => D.step x a) ih

theorem trim_lang (ha : ∀ a, a ∈ letters) : (D.trim letters ha).lang = D.lang := by
  apply GSH.ext
  intro w
  change D.yes ((D.trim letters ha).run w).val = true ↔ D.yes (D.run w) = true
  rw [D.trim_run]

end GSH.Synthesis.DFA
