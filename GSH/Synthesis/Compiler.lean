import GSH.Synthesis.Active

/-!
Compilation of generalized expressions into finite deterministic machines.
For concatenation the subset follows all cuts accepted by the first machine.
For a star the subset reopens whenever some factor finishes.
-/

set_option autoImplicit false
namespace GSH.Synthesis

variable {A : Type}

namespace DFA

variable (D E : DFA A)

def cat : DFA A where
  Q := D.Q × E.Mask
  eq := by
    letI := D.eq
    letI := maskEq E.states E.full
    exact inferInstance
  enumerate _ :=
    letI := E.eq
    D.states.flatMap (fun q => (masks E.states).map (Prod.mk q))
  complete := by
    letI := E.eq
    rintro ⟨q, s⟩
    exact List.mem_flatMap.mpr
      ⟨q, D.full _, List.mem_map.mpr ⟨s, masks_full E.full s, rfl⟩⟩
  step p a :=
    let q := D.step p.1 a
    (q, E.add (E.push p.2 a) (D.yes q))
  start := (D.start, E.add (fun _ => false) (D.yes D.start))
  yes p := E.test p.2

theorem cat_run (w : Word A) : ∃ s : E.Mask,
    (D.cat E).run w = (D.run w, s) ∧ E.Active D.lang w s := by
  induction w using right_induction with
  | nil => exact ⟨_, rfl, initial Iff.rfl⟩
  | snoc w a ih =>
    obtain ⟨s, eq, active⟩ := ih
    refine ⟨E.add (E.push s a) (D.yes (D.run (w ++ [a]))), ?_, active.next a Iff.rfl⟩
    rw [run_snoc, eq, run_snoc]
    rfl

theorem cat_lang : (D.cat E).lang = join D.lang E.lang := by
  apply GSH.ext
  intro w
  obtain ⟨s, e, h⟩ := D.cat_run E w
  change (D.cat E).yes ((D.cat E).run w) = true ↔ _
  rw [e]
  exact h.test

def star : DFA A where
  Q := Bool × D.Mask
  eq := by
    letI := maskEq D.states D.full
    exact inferInstance
  enumerate _ :=
    letI := D.eq
    [true, false].flatMap (fun b => (masks D.states).map (Prod.mk b))
  complete := by
    letI := D.eq
    rintro ⟨b, s⟩
    exact List.mem_flatMap.mpr
      ⟨b, by cases b <;> simp, List.mem_map.mpr ⟨s, masks_full D.full s, rfl⟩⟩
  step p a :=
    let u := D.push p.2 a
    let flag := D.test u
    (flag, D.add u flag)
  start := (true, D.add (fun _ => false) true)
  yes p := p.1

theorem star_run (w : Word A) : ∃ (b : Bool) (s : D.Mask),
    D.star.run w = (b, s) ∧ D.Active (Iter D.lang) w s ∧ (b = true ↔ Iter D.lang w) := by
  induction w using right_induction with
  | nil =>
    have e : true = true ↔ Iter D.lang [] := ⟨fun _ => .nil, fun _ => rfl⟩
    exact ⟨_, _, rfl, initial e, e⟩
  | snoc w a ih =>
    obtain ⟨b, s, eq, active, _⟩ := ih
    refine ⟨_, _, ?_, active.next a (active.star a), active.star a⟩
    rw [run_snoc, eq]
    rfl

theorem star_lang : D.star.lang = Iter D.lang := by
  apply GSH.ext
  intro w
  obtain ⟨b, s, e, _, h⟩ := D.star_run w
  change D.star.yes (D.star.run w) = true ↔ _
  rw [e]
  exact h

end DFA

def compile [DecidableEq A] : Expr A → DFA A
  | .empty => .empty
  | .eps => .eps
  | .atom a => .atom a
  | .sum e f => (compile e).pair (compile f) (· || ·)
  | .cat e f => (compile e).cat (compile f)
  | .compl e => (compile e).compl
  | .star e => (compile e).star

theorem compile_correct [DecidableEq A] (e : Expr A) : (compile e).lang = e.eval := by
  induction e with
  | empty => exact DFA.empty_lang
  | eps => exact DFA.eps_lang
  | atom a => exact DFA.atom_lang _
  | sum e f ih jh => rw [compile, DFA.union_lang, ih, jh]; rfl
  | cat e f ih jh => rw [compile, DFA.cat_lang, ih, jh]; rfl
  | compl e ih => rw [compile, DFA.compl_lang, ih]; rfl
  | star e ih => rw [compile, DFA.star_lang, ih]; rfl

theorem regular (e : Expr A) : Regular e.eval := by
  classical
  rw [← compile_correct e]
  exact DFA.regular _

end GSH.Synthesis
