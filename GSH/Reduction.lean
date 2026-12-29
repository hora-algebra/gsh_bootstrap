module

public import GSH.Observer

@[expose] public section

/-!
A conditional generalized star-height theorem. The remaining mathematical
obligation is existence of the systems and the certificates below. No
existence of such data for arbitrary machines is postulated as an axiom.
-/
set_option autoImplicit false

namespace GSH

variable {α Q R : Type} [DecidableEq Q] (C : Machine α Q)
variable (S : System α (Obs Q) R)

def entry (s : Q) (y : Obs Q) : Lang α :=
  both (S.graph zero y) (S.graph (basis C.start) (plus y (basis s)))

def query : Lang α := fun w => ∃ s, C.accepts s ∧ ∃ y, entry C S s y w

theorem recovery {l : List Q} {good : Obs Q ⊕ R → Lang α}
    (hn : l.Nodup) (he : ∀ q, q ∈ l)
    (p : Projects C S l) (sound : S.Sound) (cover : S.Progress good) :
    C.lang = query C S := by
  apply GSH.ext
  intro w
  have diff := output_difference C S hn he p w
  constructor
  · intro acc
    exact ⟨C.run w, acc, S.value (.inl zero) w,
        (S.graph_iff sound cover _ _ w).mpr rfl, (S.graph_iff sound cover _ _ w).mpr diff⟩
  · rintro ⟨s, hs, y, ha, hb⟩
    have a := (S.graph_iff sound cover _ _ w).mp ha
    have b := (S.graph_iff sound cover _ _ w).mp hb
    rw [diff, a] at b
    have es : C.run w = s := unique_basis b
    change C.accepts (C.run w)
    rwa [es]

theorem query_height {n : Nat} (ha : Listed α) (hq : Listed Q)
    (b : S.Bounded n) : AtMost 1 (query C S) := by
  classical
  unfold query
  apply AtMost.union hq (fun s w => C.accepts s ∧ ∃ y, entry C S s y w)
  intro s
  by_cases hs : C.accepts s
  · simp only [hs, true_and]
    apply AtMost.union (observers_listed hq) (entry C S s)
    intro y
    exact (S.graph_height ha b _ _).inter (S.graph_height ha b _ _)
  · simp only [hs, false_and]
    exact AtMost.empty

/-- The four external hypotheses of the reduction. The bound is on
ordinary *raw* words and pads. The receipt type need not be finite. -/
structure Certificate (l : List Q) (good : Obs Q ⊕ R → Lang α) (n : Nat) : Prop where
  projection : Projects C S l
  lengths : S.Bounded n
  localLaws : S.Sound
  coverage : S.Progress good

theorem reduction {n : Nat} {l : List Q} {good : Obs Q ⊕ R → Lang α}
    (ha : Listed α) (hn : l.Nodup) (he : ∀ q, q ∈ l)
    (h : Certificate C S l good n) : AtMost 1 C.lang := by
  rw [recovery C S hn he h.projection h.localLaws h.coverage]
  exact query_height C S ha ⟨l,he⟩ h.lengths

/-- An explicit open formalization target for the uniform construction.
Listing Q and the alphabet expresses finiteness without external libraries. -/
def Construction (α : Type) : Prop :=
  ∀ (Q : Type) [DecidableEq Q] (C : Machine α Q) (l : List Q),
    l.Nodup → (∀ q, q ∈ l) →
    ∃ (R : Type) (S : System α (Obs Q) R) (good : Obs Q ⊕ R → Lang α) (n : Nat),
      Certificate C S l good n

def Regular (L : Lang α) : Prop :=
  ∃ (Q : Type) (C : Machine α Q), Listed Q ∧ L = C.lang

theorem uniform_bound (ha : Listed α) (constr : Construction α)
    (L : Lang α) (reg : Regular L) : AtMost 1 L := by
  classical
  obtain ⟨Q,C,hq,rfl⟩ := reg
  obtain ⟨l,hn,he⟩ := noRepeats hq
  obtain ⟨R,S,_,_,c⟩ := constr Q C l hn he
  exact reduction C S ha hn he c

end GSH
