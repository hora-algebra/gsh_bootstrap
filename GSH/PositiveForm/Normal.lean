module

public import GSH.PositiveForm.Expressions
public import GSH.Whole.Reduction

@[expose] public section

/-!
Every graph in one bounded system uses the same finite dictionary. Recovery
expresses acceptance as a finite union of pairs of such graphs.
-/

set_option autoImplicit false

namespace GSH
namespace PositiveForm

variable {A : Type}

private noncomputable def finiteWords (alphabet : List A) (n : Nat) (L : Lang A) :
    List (Word A) := by
  classical
  exact (boundedWords alphabet n).filter (fun w => decide (L w))

private theorem finiteWords_eq {alphabet : List A} {n : Nat} {L : Lang A}
    (covers : ∀ a, a ∈ alphabet) (bound : ∀ w, L w → w.length ≤ n) :
    (fun w => w ∈ finiteWords alphabet n L) = L := by
  apply GSH.ext
  intro w
  simp only [finiteWords, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨mem_boundedWords covers (bound w h), h⟩⟩

private theorem of_certificate {Q R : Type} [DecidableEq Q] (C : Machine A Q)
    (S : System A (Obs Q) R) {l : List Q} {good : Obs Q ⊕ R → Lang A} {n : Nat}
    (ha : Listed A) (hn : l.Nodup) (he : ∀ q, q ∈ l)
    (certificate : Certificate C S l good n) :
    ∃ (D : List (Word A)) (P : List (Pair A)), ∀ w,
      C.lang w ↔ ∃ p ∈ P, side D p.first w ∧ side D p.second w := by
  classical
  obtain ⟨alphabet, covers⟩ := ha
  obtain ⟨observers, observes⟩ := observers_listed (⟨l, he⟩ : Listed Q)
  have bounded := certificate.lengths
  let D := finiteWords alphabet n S.dictionary
  have dictionary : (fun w => w ∈ D) = S.dictionary := by
    apply finiteWords_eq covers
    rintro w (⟨r, h⟩ | h)
    · exact bounded.send (.inr r) w h
    · exact bounded.pad w h
  let sideFor (x y : Obs Q) : Side A :=
    ⟨finiteWords alphabet n (S.finish (.inl x) y),
      finiteWords alphabet n (S.send (.inl x)), finiteWords alphabet n (S.last y)⟩
  have graph (x y : Obs Q) : side D (sideFor x y) = S.graph x y := by
    have direct := finiteWords_eq covers (bounded.finish (.inl x) y)
    have initial := finiteWords_eq covers (bounded.send (.inl x))
    have final : (fun w => w ∈ finiteWords alphabet n (S.last y)) = S.last y := by
      apply finiteWords_eq covers
      rintro w ⟨r, h⟩
      exact bounded.finish (.inr r) y w h
    unfold side
    change either (fun w => w ∈ finiteWords alphabet n (S.finish (.inl x) y))
      (join (fun w => w ∈ finiteWords alphabet n (S.send (.inl x)))
        (join (Iter (fun w => w ∈ D)) (fun w => w ∈ finiteWords alphabet n (S.last y)))) = _
    rw [direct, initial, dictionary, final]
    rfl
  let accepting := l.filter (fun s => decide (C.accepts s))
  let term (s : Q) (y : Obs Q) : Pair A :=
    ⟨sideFor zero y, sideFor (basis C.start) (plus y (basis s))⟩
  let P := accepting.flatMap (fun s => observers.map (term s))
  refine ⟨D, P, fun w => ?_⟩
  rw [recovery C S hn he certificate.projection certificate.localLaws certificate.coverage]
  constructor
  · rintro ⟨s, hs, y, first, second⟩
    have hs' : s ∈ accepting := List.mem_filter.mpr ⟨he s, decide_eq_true hs⟩
    refine ⟨term s y, List.mem_flatMap.mpr ⟨s, hs', List.mem_map_of_mem (observes y)⟩, ?_, ?_⟩
    · change side D (sideFor zero y) w
      rwa [graph]
    · change side D (sideFor (basis C.start) (plus y (basis s))) w
      rwa [graph]
  · rintro ⟨p, hp, first, second⟩
    obtain ⟨s, hs, termMem⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp termMem
    have accepts : C.accepts s := of_decide_eq_true (List.mem_filter.mp hs).2
    refine ⟨s, accepts, y, ?_, ?_⟩
    · change side D (sideFor zero y) w at first
      rwa [graph] at first
    · change side D (sideFor (basis C.start) (plus y (basis s))) w at second
      rwa [graph] at second

private theorem of_empty_alphabet (empty : ¬ Nonempty A) (L : Lang A) :
    ∃ (D : List (Word A)) (P : List (Pair A)), ∀ w,
      L w ↔ ∃ p ∈ P, side D p.first w ∧ side D p.second w := by
  classical
  let s : Side A := ⟨[[]], [], []⟩
  refine ⟨[], if L [] then [⟨s, s⟩] else [], fun w => ?_⟩
  have nil : w = [] := by
    cases w with
    | nil => rfl
    | cons a _ => exact (empty ⟨a⟩).elim
  subst w
  by_cases h : L [] <;> simp [h, s, side, either, join]

end PositiveForm

/-- Over a listed alphabet, the universal construction gives a finite union
of intersections of two complement-free height-one sides. Every side uses
the same finite dictionary under its star. -/
theorem normal_form_of_universal {A : Type} (yes : Whole.Universal)
    (ha : Listed A) (L : Lang A) (regular : Regular L) :
    ∃ (D : List (Word A)) (P : List (PositiveForm.Pair A)), ∀ w,
      L w ↔ ∃ p ∈ P, PositiveForm.side D p.first w ∧ PositiveForm.side D p.second w := by
  classical
  by_cases populated : Nonempty A
  · obtain ⟨Q, C, hq, rfl⟩ := regular
    obtain ⟨l, hn, he⟩ := noRepeats hq
    obtain ⟨R, S, _, _, certificate⟩ := yes.construct populated ha Q C l hn he
    exact PositiveForm.of_certificate C S ha hn he certificate
  · exact PositiveForm.of_empty_alphabet populated L

end GSH
