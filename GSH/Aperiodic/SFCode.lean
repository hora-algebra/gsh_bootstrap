module

public import GSH.Aperiodic.SFMonoid

@[expose] public section

/-!
Cut the word immediately after each occurrence of the distinguished letter.
The coded language of complete blocks has a star-free domain. Cutting at a
boundary in the image always lifts to a cut in the source. These two facts,
together with unique decoding, handle concatenation and complement.
-/

set_option autoImplicit false
namespace GSH.SF

variable {A M : Type} {D : Monoid M}

/-- Only letters from B occur. The ambient alphabet stays fixed. -/
def over (B : List A) : Lang A := fun w => ∀ a ∈ w, a ∈ B

theorem over_append {B : List A} {u v : Word A} :
    over B (u ++ v) ↔ over B u ∧ over B v := by
  simp only [over, List.mem_append, or_imp, forall_and]

theorem over_cons {B : List A} {c : A} {v : Word A} :
    over B (c :: v) ↔ c ∈ B ∧ over B v := by
  simp [over, or_imp, forall_and]

theorem over_extend {B : List A} {u : Word A} (h : over B u) (c : A) :
    over (c :: B) u := fun a ha => List.mem_cons_of_mem c (h a ha)

theorem over_singleton (c : A) (B : List A) : over (c :: B) [c] := by
  simp [over]

theorem univ : AtMost 0 (fun _ : Word A => True) := by
  have e : (fun _ : Word A => True) = neg (fun _ => False) :=
    GSH.ext fun _ => by simp [neg]
  rw [e]
  exact AtMost.empty.compl

theorem guard (P : Prop) {L : Lang A} (h : AtMost 0 L) :
    AtMost 0 (fun w => P ∧ L w) := by
  by_cases p : P
  · simpa only [p, true_and] using h
  · simp only [p, false_and]
    exact AtMost.empty

theorem over_starFree (ha : Listed A) (B : List A) : AtMost 0 (over B) := by
  let any : Lang A := fun _ => True
  let hit (a : A) := join any (join (fun w => w = [a]) any)
  have e : over B = neg (fun w => ∃ a, a ∉ B ∧ hit a w) := by
    apply GSH.ext
    intro w
    constructor
    · rintro h ⟨a, out, u, t, _, ⟨v, x, rfl, _, rfl⟩, rfl⟩
      exact out (h a (by simp))
    · intro h a hw
      apply Classical.byContradiction
      intro out
      obtain ⟨u, t, rfl⟩ := List.mem_iff_append.mp hw
      exact h ⟨a, out, u, a :: t, trivial, ⟨[a], t, rfl, trivial, rfl⟩, rfl⟩
  rw [e]
  exact (AtMost.union ha (fun a w => a ∉ B ∧ hit a w)
    (fun a => guard _ (univ.cat ((AtMost.singleton [a]).cat univ)))).compl

def fiber (F : D.Hom A) (B : List A) (x : M) : Lang A :=
  fun w => over B w ∧ F.read w = x

inductive Code (F : D.Hom A) (B : List A) (c : A) : Word A → Word M → Prop
  | nil : Code F B c [] []
  | cons {u v : Word A} {xs : Word M} (letters : over B u) (tail : Code F B c v xs) :
      Code F B c (u ++ c :: v) (F.read u :: xs)

def decode (F : D.Hom A) (B : List A) (c : A) (L : Lang M) : Lang A :=
  fun w => ∃ xs, Code F B c w xs ∧ L xs

namespace Code

variable {F : D.Hom A} {B : List A} {c : A}
variable {u v : Word A} {xs ys : Word M}

theorem append (h : Code F B c u xs) (k : Code F B c v ys) :
    Code F B c (u ++ v) (xs ++ ys) := by
  induction h with
  | nil => exact k
  | cons b _ ih =>
    rw [List.append_assoc, List.cons_append, List.cons_append]
    exact .cons b ih

theorem split (h : Code F B c u (xs ++ ys)) :
    ∃ l r, Code F B c l xs ∧ Code F B c r ys ∧ u = l ++ r := by
  induction xs generalizing u with
  | nil => exact ⟨[], u, .nil, h, rfl⟩
  | cons m xs ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons w t _ b g =>
      obtain ⟨l, r, p, q, rfl⟩ := ih g
      exact ⟨w ++ c :: l, r, .cons b p, q, by simp⟩

private theorem boundary {u' v' : Word A} (hu : c ∉ u) (hu' : c ∉ u')
    (e : u ++ c :: v = u' ++ c :: v') : u = u' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => exact ⟨rfl, (List.cons.inj e).2⟩
    | cons b u' => exact False.elim (hu' (List.mem_cons.mpr (.inl (List.cons.inj e).1)))
  | cons a u ih =>
    cases u' with
    | nil => exact False.elim (hu (List.mem_cons.mpr (.inl (List.cons.inj e).1.symm)))
    | cons b u' =>
      have ⟨x, y⟩ := List.cons.inj e
      have ⟨p, q⟩ := ih (fun h => hu (.tail _ h)) (fun h => hu' (.tail _ h)) y
      exact ⟨by rw [x, p], q⟩

theorem unique (hc : c ∉ B) (h : Code F B c u xs) (k : Code F B c v ys) (e : u = v) :
    xs = ys := by
  induction h generalizing v ys with
  | nil =>
    cases k with
    | nil => rfl
    | cons => simp at e
  | cons a _ ih =>
    cases k with
    | nil => simp at e
    | cons b g =>
      obtain ⟨rfl, rfl⟩ := boundary (fun t => hc (a c t)) (fun t => hc (b c t)) e
      exact congrArg (List.cons _) (ih g rfl)

theorem value (h : Code F B c u xs) :
    F.read (c :: u) = ((D.localMap (F.read [c])).read xs).val := by
  induction h with
  | nil => rfl
  | @cons u v xs _ _ ih =>
    change F.read (([c] ++ u) ++ c :: v) = _
    rw [F.append, F.append, ih, D.local_cons]

theorem support (h : Code F B c u xs) : over (c :: B) u := by
  induction h with
  | nil => simp [over]
  | cons a _ ih =>
    exact over_append.mpr ⟨over_extend a c, over_cons.mpr ⟨List.mem_cons_self, ih⟩⟩

theorem last (h : Code F B c u xs) : u = [] ∨ ∃ w, u = w ++ [c] := by
  induction h with
  | nil => exact .inl rfl
  | @cons u v xs _ _ ih =>
    right
    rcases ih with rfl | ⟨w, rfl⟩
    · exact ⟨u, rfl⟩
    · exact ⟨u ++ c :: w, by simp⟩

theorem factor (F : D.Hom A) {u : Word A} (letters : over (c :: B) u) :
    ∃ z v xs, Code F B c z xs ∧ over B v ∧ u = z ++ v := by
  by_cases present : c ∈ u
  · obtain ⟨s, t, e, absent⟩ := List.eq_append_cons_of_mem present
    have parts := over_append.mp (e ▸ letters : over (c :: B) (s ++ c :: t))
    have allowed : over B s := fun a ha =>
      (List.mem_cons.mp (parts.1 a ha)).resolve_left (fun p => absent (p ▸ ha))
    have smaller : t.length < u.length := by simp [e]; omega
    obtain ⟨z, v, xs, h, b, rfl⟩ := factor F (over_cons.mp parts.2).2
    exact ⟨s ++ c :: z, v, F.read s :: xs, .cons allowed h, b, by simp [e]⟩
  · exact ⟨[], u, [], .nil, fun a ha =>
      (List.mem_cons.mp (letters a ha)).resolve_left (fun p => present (p ▸ ha)), rfl⟩
termination_by u.length

end Code

end GSH.SF
